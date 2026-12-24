module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice

@[expose] public section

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

end LinearMultiplicityRulers
