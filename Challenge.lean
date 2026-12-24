module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice

@[expose] public section

/-!
# Unconditional Adjacent-Gap Diameter Lower Bound and Small-Order Optimality for Linear-Multiplicity Rulers

Standalone statement surface for linear-multiplicity rulers (`LM-rulers`, Gupta and O'Bryant,
`arXiv:2605.14229`, Problem 7; OEIS `A392517`; `FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean`),
formalizing the universal adjacent-gap diameter lower bound `gapLowerBound n ≤ A.sup id` for all `n ≥ 1`
together with explicit optimal `n`-mark witnesses and global optimality for `1 ≤ n ≤ 28`.
-/

namespace LinearMultiplicityRulers

/-- The number of representations of `d` as a positive difference of marks of `A`. -/
def differenceCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.filter fun x => x + d ∈ A).card

/-- Every positive difference `d` occurs at most `d - 1` times. -/
def IsLMRuler (A : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 (A.sup id), differenceCount A d ≤ d - 1

instance (A : Finset ℕ) : Decidable (IsLMRuler A) := by
  unfold IsLMRuler
  infer_instance

/-- Sum of the first `n - 1` entries in the gap list `2, 3, 3, 4, 4, 4, ...` (OEIS A392517). -/
def gapLowerBound (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i => List.replicate (i + 1) (i + 2)).take (n - 1)).sum

/-- Combined existence and global diameter optimality of an `n`-mark LM-ruler attaining `gapLowerBound n`. -/
def OptimalLM (n : ℕ) : Prop :=
  (∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n) ∧
  (∀ A : Finset ℕ, 0 ∈ A → A.card = n → IsLMRuler A → gapLowerBound n ≤ A.sup id)

/-- **Universal Diameter Lower Bound (`∀ n ≥ 1`)**: every `n`-mark linear-multiplicity ruler `A`
containing `0` has diameter `A.sup id` at least `gapLowerBound n`. -/
theorem lm_diameter_ge_gap_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℕ)
    (h0 : 0 ∈ A) (hc : A.card = n) (hLM : IsLMRuler A) :
    gapLowerBound n ≤ A.sup id := by
  sorry

/-- **Explicit Attainment for `1 ≤ n ≤ 28`**: for every `1 ≤ n ≤ 28`, there exists an explicit
`n`-mark LM-ruler containing `0` whose diameter equals `gapLowerBound n` (up to diameter `160`). -/
theorem lm_diameter_attains_gap_bound_le_28 (n : ℕ) (h1 : 1 ≤ n) (h28 : n ≤ 28) :
    ∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  sorry

/-- **Global Diameter Optimality (`OptimalLM n`) for `1 ≤ n ≤ 28`**. -/
theorem optimal_lm_le_28 (n : ℕ) (h1 : 1 ≤ n) (h28 : n ≤ 28) :
    OptimalLM n := by
  sorry

end LinearMultiplicityRulers
