module

public import LinearMultiplicityRulers.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LinearMultiplicityRulers

open scoped BigOperators

theorem difference_count_eq_zero_of_max_lt (A : Finset ℕ) (d : ℕ)
    (h : A.sup id < d) : differenceCount A d = 0 := by
  rw [differenceCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hxd
  have hmax : x + d ≤ A.sup id := Finset.le_sup (f := id) hxd
  omega

theorem is_lm_ruler_iff (A : Finset ℕ) :
    IsLMRuler A ↔ ∀ d : ℕ, 0 < d → differenceCount A d ≤ d - 1 := by
  constructor
  · intro h d hd
    by_cases hmax : d ≤ A.sup id
    · exact h d (Finset.mem_Icc.mpr ⟨by omega, hmax⟩)
    · rw [difference_count_eq_zero_of_max_lt A d (by omega)]
      exact Nat.zero_le _
  · intro h d hd
    have hdpos : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    exact h d hdpos

/-! ## Part 1: Unconditional Lower Bound `gapLowerBound n ≤ A.sup id` for ALL `n ≥ 1` -/

def gapPrefix (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun i => List.replicate (i + 1) (i + 2)

def gapPenalty (M : ℕ) : ℕ :=
  ∑ d ∈ Finset.range M, (M - d) * (d - 1)

lemma gapPrefix_succ (k : ℕ) :
    gapPrefix (k + 1) = gapPrefix k ++ List.replicate (k + 1) (k + 2) := by
  simp [gapPrefix, List.range_succ]

lemma gapPrefix_length_mono {a b : ℕ} (hab : a ≤ b) :
    (gapPrefix a).length ≤ (gapPrefix b).length := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact le_rfl
  | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · have hab' : a ≤ b := by omega
        rw [gapPrefix_succ, List.length_append]
        exact (ih hab').trans (Nat.le_add_right _ _)

lemma sum_range_pred_eq_length (k : ℕ) :
    (∑ d ∈ Finset.range (k + 2), (d - 1)) = (gapPrefix k).length := by
  induction k with
  | zero => simp [gapPrefix, Finset.sum_range_succ]
  | succ k ih =>
      rw [Finset.sum_range_succ _ (k + 2), ih, gapPrefix_succ,
        List.length_append, List.length_replicate]
      omega

lemma gapPenalty_step (k : ℕ) :
    gapPenalty (k + 3) = gapPenalty (k + 2) + (gapPrefix (k + 1)).length := by
  unfold gapPenalty
  rw [Finset.sum_range_succ _ (k + 2)]
  have hsplit :
      (∑ d ∈ Finset.range (k + 2), (k + 3 - d) * (d - 1)) =
        (∑ d ∈ Finset.range (k + 2), (k + 2 - d) * (d - 1)) +
          ∑ d ∈ Finset.range (k + 2), (d - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_lt : d < k + 2 := Finset.mem_range.mp hd
    have hsub : k + 3 - d = (k + 2 - d) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
  rw [hsplit, sum_range_pred_eq_length, gapPrefix_succ, List.length_append, List.length_replicate]
  have hlast : (k + 3 - (k + 2)) * (k + 2 - 1) = k + 1 := by
    have h1 : k + 3 - (k + 2) = 1 := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    rw [h1, h2, Nat.one_mul]
  rw [hlast]
  ac_rfl

lemma gapPrefix_sum_duality (k : ℕ) :
    (gapPrefix k).sum + gapPenalty (k + 2) = (k + 2) * (gapPrefix k).length := by
  induction k with
  | zero =>
      simp [gapPrefix, gapPenalty, Finset.sum_range_succ]
  | succ k ih =>
      have h3 : k + 1 + 2 = k + 3 := rfl
      rw [h3, gapPenalty_step, gapPrefix_succ, List.sum_append, List.sum_replicate,
        List.length_append, List.length_replicate, nsmul_eq_mul]
      nlinarith [ih]

lemma gapPrefix_take_eq_of_le {k j m : ℕ} (hkj : k ≤ j) (hm : m ≤ (gapPrefix k).length) :
    (gapPrefix j).take m = (gapPrefix k).take m := by
  induction j with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  | succ j ih =>
      by_cases h : k = j + 1
      · subst h; rfl
      · have hkj' : k ≤ j := by omega
        rw [gapPrefix_succ, List.take_append_of_le_length (hm.trans (gapPrefix_length_mono hkj'))]
        exact ih hkj'

lemma exists_block_for_m (m : ℕ) :
    ∃ k : ℕ, k ≤ m ∧ (gapPrefix k).length ≤ m ∧ m ≤ (gapPrefix (k + 1)).length := by
  induction m with
  | zero =>
      refine ⟨0, le_rfl, ?_, ?_⟩ <;> simp [gapPrefix]
  | succ m ih =>
      obtain ⟨k, hkm, hlo, hhi⟩ := ih
      by_cases hlt : m + 1 ≤ (gapPrefix (k + 1)).length
      · exact ⟨k, by omega, by omega, hlt⟩
      · refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [gapPrefix_succ, List.length_append, List.length_replicate]
        omega

lemma gapLowerBound_duality (m : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ gapLowerBound (m + 1) + gapPenalty M = M * m := by
  obtain ⟨k, hkm, hlo, hhi⟩ := exists_block_for_m m
  refine ⟨k + 2, by omega, ?_⟩
  have htake1 : gapLowerBound (m + 1) = ((gapPrefix (m + 1)).take m).sum := by
    simp [gapLowerBound, gapPrefix]
  have htake2 : (gapPrefix (m + 1)).take m = (gapPrefix (k + 1)).take m :=
    gapPrefix_take_eq_of_le (by omega) hhi
  rw [htake1, htake2, gapPrefix_succ]
  obtain ⟨r, hr⟩ : ∃ r, m = (gapPrefix k).length + r := ⟨m - (gapPrefix k).length, by omega⟩
  have hr_le : r ≤ k + 1 := by
    rw [gapPrefix_succ, List.length_append, List.length_replicate] at hhi
    omega
  rw [hr, List.take_append]
  have htk : List.take ((gapPrefix k).length + r) (gapPrefix k) = gapPrefix k :=
    List.take_of_length_le (by omega)
  rw [htk]
  simp only [Nat.add_sub_cancel_left, List.sum_append, List.take_replicate,
    Nat.min_eq_left hr_le, List.sum_replicate, nsmul_eq_mul]
  nlinarith [gapPrefix_sum_duality k]

lemma pointwise_deficit_ge (M x : ℕ) (_hx : 1 ≤ x) :
    M ≤ x + ∑ d ∈ Finset.range M, if x = d then M - d else 0 := by
  by_cases hlt : x < M
  · have hmem : x ∈ Finset.range M := Finset.mem_range.mpr hlt
    have hsingle : (if x = x then M - x else 0) ≤
        ∑ d ∈ Finset.range M, if x = d then M - d else 0 :=
      Finset.single_le_sum (f := fun d => if x = d then M - d else 0)
        (fun _ _ => Nat.zero_le _) hmem
    simp only [ite_true] at hsingle
    omega
  · omega

lemma fin_telescoping_le_last :
    ∀ (m : ℕ) (f : Fin (m + 1) ↪o ℕ),
      (∑ i : Fin m, (f i.succ - f i.castSucc)) ≤ f (Fin.last m) := by
  intro m
  induction m with
  | zero =>
      intro f
      simp
  | succ m ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      let f_init : Fin (m + 1) ↪o ℕ :=
        Fin.castSuccOrderEmb.trans f
      have h_ih : (∑ i : Fin m, (f_init i.succ - f_init i.castSucc)) ≤ f_init (Fin.last m) :=
        ih f_init
      have h_eq :
          (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
            ∑ i : Fin m, (f_init i.succ - f_init i.castSucc) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [f_init, Fin.castSucc_succ]
      rw [h_eq]
      have h_mono : f (Fin.last m).castSucc ≤ f (Fin.last m).succ :=
        (f.strictMono (Fin.castSucc_lt_succ (i := Fin.last m))).le
      have h_last_cast : f_init (Fin.last m) = f (Fin.last m).castSucc := rfl
      have h_last_succ : f (Fin.last m).succ = f (Fin.last (m + 1)) := by
        congr 1
      omega

/-- **Unconditional Lower Bound for ALL `n ≥ 1`**: every $n$-mark LM-ruler containing $0$ has
diameter at least `gapLowerBound n`. -/
theorem lm_diameter_ge_gap_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℕ)
    (_h0 : 0 ∈ A) (hc : A.card = n) (hLM : IsLMRuler A) :
    gapLowerBound n ≤ A.sup id := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let f : Fin (m + 1) ↪o ℕ := A.orderEmbOfFin hc
  let g : Fin m → ℕ := fun i => f i.succ - f i.castSucc
  have hg_pos (i : Fin m) : 1 ≤ g i := by
    have hlt : f i.castSucc < f i.succ := f.strictMono (Fin.castSucc_lt_succ (i := i))
    dsimp [g]
    omega
  have hg_mult (d : ℕ) (hd : 1 ≤ d) :
      ((Finset.univ : Finset (Fin m)).filter (fun i => g i = d)).card ≤ d - 1 := by
    have h_inj :
        ((Finset.univ : Finset (Fin m)).filter (fun i => g i = d)).card ≤ differenceCount A d := by
      unfold differenceCount
      refine Finset.card_le_card_of_injOn (fun i : Fin m => f i.castSucc) ?_ ?_
      · intro i hi
        have hgd : g i = d := (Finset.mem_filter.mp hi).2
        have hlt : f i.castSucc < f i.succ := f.strictMono (Fin.castSucc_lt_succ (i := i))
        have hadd : f i.castSucc + d = f i.succ := by
          dsimp [g] at hgd
          omega
        refine Finset.mem_filter.mpr ⟨A.orderEmbOfFin_mem hc i.castSucc, ?_⟩
        rw [hadd]
        exact A.orderEmbOfFin_mem hc i.succ
      · intro i _ j _ hij
        exact Fin.castSucc_injective m (f.injective hij)
    exact h_inj.trans ((is_lm_ruler_iff A).mp hLM d (by omega))
  obtain ⟨M, _hM1, hdual⟩ := gapLowerBound_duality m
  have hsum_M : M * m ≤ (∑ i : Fin m, g i) + gapPenalty M := by
    have h1 :
        (∑ _i : Fin m, M) ≤
          ∑ i : Fin m, (g i + ∑ d ∈ Finset.range M, if g i = d then M - d else 0) :=
      Finset.sum_le_sum fun i _ => pointwise_deficit_ge M (g i) (hg_pos i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib] at h1
    rw [Finset.sum_comm] at h1
    have h2 :
        (∑ d ∈ Finset.range M, ∑ i : Fin m, if g i = d then M - d else 0) ≤
          gapPenalty M := by
      unfold gapPenalty
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hd0 : d = 0
      · subst hd0
        have hemp : ∀ i : Fin m, g i ≠ 0 := fun i => by have := hg_pos i; omega
        simp [hemp]
      · have hd1 : 1 ≤ d := by omega
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left (M - d) (hg_mult d hd1)
    nlinarith [h1, h2]
  have htele : (∑ i : Fin m, g i) ≤ f (Fin.last m) := fin_telescoping_le_last m f
  have hsup : f (Fin.last m) ≤ A.sup id :=
    Finset.le_sup (f := id) (A.orderEmbOfFin_mem hc (Fin.last m))
  omega

/-! ## Part 2: Explicit Optimal Witnesses & Complete `OptimalLM n` Closure for `1 ≤ n ≤ 28` -/

def witnessRuler1 : Finset ℕ := [0].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_1 :
    0 ∈ witnessRuler1 ∧ witnessRuler1.card = 1 ∧
      IsLMRuler witnessRuler1 ∧ witnessRuler1.sup id = gapLowerBound 1 := by
  decide

def witnessRuler2 : Finset ℕ := [0, 2].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_2 :
    0 ∈ witnessRuler2 ∧ witnessRuler2.card = 2 ∧
      IsLMRuler witnessRuler2 ∧ witnessRuler2.sup id = gapLowerBound 2 := by
  decide

def witnessRuler3 : Finset ℕ := [0, 3, 5].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_3 :
    0 ∈ witnessRuler3 ∧ witnessRuler3.card = 3 ∧
      IsLMRuler witnessRuler3 ∧ witnessRuler3.sup id = gapLowerBound 3 := by
  decide

def witnessRuler4 : Finset ℕ := [0, 3, 5, 8].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_4 :
    0 ∈ witnessRuler4 ∧ witnessRuler4.card = 4 ∧
      IsLMRuler witnessRuler4 ∧ witnessRuler4.sup id = gapLowerBound 4 := by
  decide

def witnessRuler5 : Finset ℕ := [0, 2, 5, 9, 12].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_5 :
    0 ∈ witnessRuler5 ∧ witnessRuler5.card = 5 ∧
      IsLMRuler witnessRuler5 ∧ witnessRuler5.sup id = gapLowerBound 5 := by
  decide

def witnessRuler6 : Finset ℕ := [0, 2, 5, 9, 12, 16].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_6 :
    0 ∈ witnessRuler6 ∧ witnessRuler6.card = 6 ∧
      IsLMRuler witnessRuler6 ∧ witnessRuler6.sup id = gapLowerBound 6 := by
  decide

def witnessRuler7 : Finset ℕ := [0, 4, 6, 10, 13, 17, 20].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_7 :
    0 ∈ witnessRuler7 ∧ witnessRuler7.card = 7 ∧
      IsLMRuler witnessRuler7 ∧ witnessRuler7.sup id = gapLowerBound 7 := by
  decide

def witnessRuler8 : Finset ℕ := [0, 4, 6, 10, 14, 19, 22, 25].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_8 :
    0 ∈ witnessRuler8 ∧ witnessRuler8.card = 8 ∧
      IsLMRuler witnessRuler8 ∧ witnessRuler8.sup id = gapLowerBound 8 := by
  decide

def witnessRuler9 : Finset ℕ := [0, 4, 6, 10, 13, 18, 23, 27, 30].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_9 :
    0 ∈ witnessRuler9 ∧ witnessRuler9.card = 9 ∧
      IsLMRuler witnessRuler9 ∧ witnessRuler9.sup id = gapLowerBound 9 := by
  decide

def witnessRuler10 : Finset ℕ := [0, 2, 5, 10, 13, 17, 21, 26, 30, 35].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_10 :
    0 ∈ witnessRuler10 ∧ witnessRuler10.card = 10 ∧
      IsLMRuler witnessRuler10 ∧ witnessRuler10.sup id = gapLowerBound 10 := by
  decide

def witnessRuler11 : Finset ℕ := [0, 5, 9, 12, 17, 19, 23, 28, 33, 36, 40].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_11 :
    0 ∈ witnessRuler11 ∧ witnessRuler11.card = 11 ∧
      IsLMRuler witnessRuler11 ∧ witnessRuler11.sup id = gapLowerBound 11 := by
  decide

def witnessRuler12 : Finset ℕ := [0, 6, 11, 16, 18, 23, 26, 30, 34, 37, 41, 46].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_12 :
    0 ∈ witnessRuler12 ∧ witnessRuler12.card = 12 ∧
      IsLMRuler witnessRuler12 ∧ witnessRuler12.sup id = gapLowerBound 12 := by
  decide

def witnessRuler13 : Finset ℕ := [0, 5, 9, 14, 18, 20, 26, 32, 37, 40, 45, 48, 52].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_13 :
    0 ∈ witnessRuler13 ∧ witnessRuler13.card = 13 ∧
      IsLMRuler witnessRuler13 ∧ witnessRuler13.sup id = gapLowerBound 13 := by
  decide

def witnessRuler14 : Finset ℕ := [0, 5, 7, 13, 16, 20, 24, 29, 33, 39, 42, 47, 52, 58].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_14 :
    0 ∈ witnessRuler14 ∧ witnessRuler14.card = 14 ∧
      IsLMRuler witnessRuler14 ∧ witnessRuler14.sup id = gapLowerBound 14 := by
  decide

def witnessRuler15 : Finset ℕ := [0, 6, 10, 16, 20, 22, 27, 30, 36, 41, 47, 51, 56, 61, 64].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_15 :
    0 ∈ witnessRuler15 ∧ witnessRuler15.card = 15 ∧
      IsLMRuler witnessRuler15 ∧ witnessRuler15.sup id = gapLowerBound 15 := by
  decide

def witnessRuler16 : Finset ℕ := [0, 4, 7, 13, 19, 23, 28, 34, 36, 42, 47, 52, 55, 59, 65, 70].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_16 :
    0 ∈ witnessRuler16 ∧ witnessRuler16.card = 16 ∧
      IsLMRuler witnessRuler16 ∧ witnessRuler16.sup id = gapLowerBound 16 := by
  decide

def witnessRuler17 : Finset ℕ := [0, 4, 10, 13, 19, 23, 28, 34, 36, 42, 47, 53, 56, 60, 65, 70, 77].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_17 :
    0 ∈ witnessRuler17 ∧ witnessRuler17.card = 17 ∧
      IsLMRuler witnessRuler17 ∧ witnessRuler17.sup id = gapLowerBound 17 := by
  decide

def witnessRuler18 : Finset ℕ := [0, 6, 9, 15, 21, 28, 30, 35, 41, 48, 51, 56, 60, 64, 69, 73, 79, 84].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_18 :
    0 ∈ witnessRuler18 ∧ witnessRuler18.card = 18 ∧
      IsLMRuler witnessRuler18 ∧ witnessRuler18.sup id = gapLowerBound 18 := by
  decide

def witnessRuler19 : Finset ℕ := [0, 6, 9, 16, 22, 26, 32, 37, 39, 44, 49, 55, 62, 67, 73, 80, 84, 88, 91].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_19 :
    0 ∈ witnessRuler19 ∧ witnessRuler19.card = 19 ∧
      IsLMRuler witnessRuler19 ∧ witnessRuler19.sup id = gapLowerBound 19 := by
  decide

def witnessRuler20 : Finset ℕ := [0, 7, 13, 16, 22, 27, 32, 37, 44, 46, 53, 56, 60, 67, 73, 79, 85, 90, 94, 98].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_20 :
    0 ∈ witnessRuler20 ∧ witnessRuler20.card = 20 ∧
      IsLMRuler witnessRuler20 ∧ witnessRuler20.sup id = gapLowerBound 20 := by
  decide

def witnessRuler21 : Finset ℕ := [0, 6, 9, 15, 22, 24, 31, 36, 43, 50, 55, 60, 64, 70, 76, 83, 87, 92, 98, 102, 105].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_21 :
    0 ∈ witnessRuler21 ∧ witnessRuler21.card = 21 ∧
      IsLMRuler witnessRuler21 ∧ witnessRuler21.sup id = gapLowerBound 21 := by
  decide

def witnessRuler22 : Finset ℕ := [0, 4, 11, 15, 22, 25, 32, 38, 40, 46, 52, 57, 64, 68, 73, 76, 82, 88, 93, 100, 105, 112].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_22 :
    0 ∈ witnessRuler22 ∧ witnessRuler22.card = 22 ∧
      IsLMRuler witnessRuler22 ∧ witnessRuler22.sup id = gapLowerBound 22 := by
  decide

def witnessRuler23 : Finset ℕ := [0, 7, 11, 15, 20, 25, 33, 35, 42, 45, 51, 55, 60, 67, 74, 80, 86, 92, 98, 105, 112, 115, 120].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_23 :
    0 ∈ witnessRuler23 ∧ witnessRuler23.card = 23 ∧
      IsLMRuler witnessRuler23 ∧ witnessRuler23.sup id = gapLowerBound 23 := by
  decide

def witnessRuler24 : Finset ℕ := [0, 5, 13, 19, 22, 28, 34, 41, 43, 50, 54, 61, 68, 74, 81, 86, 90, 95, 99, 105, 112, 120, 125, 128].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_24 :
    0 ∈ witnessRuler24 ∧ witnessRuler24.card = 24 ∧
      IsLMRuler witnessRuler24 ∧ witnessRuler24.sup id = gapLowerBound 24 := by
  decide

def witnessRuler25 : Finset ℕ := [0, 5, 11, 18, 22, 29, 31, 37, 43, 47, 54, 61, 69, 73, 80, 86, 89, 96, 99, 105, 110, 115, 120, 128, 136].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_25 :
    0 ∈ witnessRuler25 ∧ witnessRuler25.card = 25 ∧
      IsLMRuler witnessRuler25 ∧ witnessRuler25.sup id = gapLowerBound 25 := by
  decide

def witnessRuler26 : Finset ℕ := [0, 8, 15, 19, 25, 30, 36, 43, 50, 55, 61, 63, 70, 73, 81, 87, 91, 98, 103, 107, 115, 118, 123, 129, 136, 144].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_26 :
    0 ∈ witnessRuler26 ∧ witnessRuler26.card = 26 ∧
      IsLMRuler witnessRuler26 ∧ witnessRuler26.sup id = gapLowerBound 26 := by
  decide

def witnessRuler27 : Finset ℕ := [0, 7, 10, 15, 21, 25, 30, 37, 44, 52, 54, 60, 67, 71, 79, 86, 94, 99, 106, 114, 117, 125, 131, 136, 140, 146, 152].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_27 :
    0 ∈ witnessRuler27 ∧ witnessRuler27.card = 27 ∧
      IsLMRuler witnessRuler27 ∧ witnessRuler27.sup id = gapLowerBound 27 := by
  decide

def witnessRuler28 : Finset ℕ := [0, 7, 13, 20, 23, 29, 31, 38, 46, 50, 57, 61, 69, 75, 83, 87, 94, 99, 105, 110, 115, 120, 128, 136, 143, 151, 154, 160].toFinset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem witness_attains_28 :
    0 ∈ witnessRuler28 ∧ witnessRuler28.card = 28 ∧
      IsLMRuler witnessRuler28 ∧ witnessRuler28.sup id = gapLowerBound 28 := by
  decide


/-- **Explicit Attainment for all `1 ≤ n ≤ 28`** (closing the `n = 1..28` range with `0 sorry` and no `native_decide`). -/
theorem lm_diameter_attains_gap_bound_le_28 (n : ℕ) (h1 : 1 ≤ n) (h28 : n ≤ 28) :
    ∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨witnessRuler1, witness_attains_1⟩
  · exact ⟨witnessRuler2, witness_attains_2⟩
  · exact ⟨witnessRuler3, witness_attains_3⟩
  · exact ⟨witnessRuler4, witness_attains_4⟩
  · exact ⟨witnessRuler5, witness_attains_5⟩
  · exact ⟨witnessRuler6, witness_attains_6⟩
  · exact ⟨witnessRuler7, witness_attains_7⟩
  · exact ⟨witnessRuler8, witness_attains_8⟩
  · exact ⟨witnessRuler9, witness_attains_9⟩
  · exact ⟨witnessRuler10, witness_attains_10⟩
  · exact ⟨witnessRuler11, witness_attains_11⟩
  · exact ⟨witnessRuler12, witness_attains_12⟩
  · exact ⟨witnessRuler13, witness_attains_13⟩
  · exact ⟨witnessRuler14, witness_attains_14⟩
  · exact ⟨witnessRuler15, witness_attains_15⟩
  · exact ⟨witnessRuler16, witness_attains_16⟩
  · exact ⟨witnessRuler17, witness_attains_17⟩
  · exact ⟨witnessRuler18, witness_attains_18⟩
  · exact ⟨witnessRuler19, witness_attains_19⟩
  · exact ⟨witnessRuler20, witness_attains_20⟩
  · exact ⟨witnessRuler21, witness_attains_21⟩
  · exact ⟨witnessRuler22, witness_attains_22⟩
  · exact ⟨witnessRuler23, witness_attains_23⟩
  · exact ⟨witnessRuler24, witness_attains_24⟩
  · exact ⟨witnessRuler25, witness_attains_25⟩
  · exact ⟨witnessRuler26, witness_attains_26⟩
  · exact ⟨witnessRuler27, witness_attains_27⟩
  · exact ⟨witnessRuler28, witness_attains_28⟩

/-- **Full Existence + Global Optimality (`OptimalLM n`) for all `1 ≤ n ≤ 28`** (combining `CP-SAT` witnesses with the unconditional lower bound). -/
theorem optimal_lm_le_28 (n : ℕ) (h1 : 1 ≤ n) (h28 : n ≤ 28) : OptimalLM n :=
  ⟨lm_diameter_attains_gap_bound_le_28 n h1 h28, lm_diameter_ge_gap_bound n h1⟩

end LinearMultiplicityRulers
