# Unconditional Adjacent-Gap Diameter Lower Bound and Small-Order Optimality for Linear-Multiplicity Rulers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634326.svg)](https://doi.org/10.5281/zenodo.25634326)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization proving the universal adjacent-gap diameter lower bound `gapLowerBound n ≤ A.sup id` for **all `n ≥ 1`** linear-multiplicity rulers (`arXiv:2605.14229`, OEIS `A392517`, `FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean`), together with explicit kernel-verified optimal witnesses and global optimality `OptimalLM n` for **`1 ≤ n ≤ 28`** (up to diameter `L = 160`).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`LinearMultiplicityRulers.lm_diameter_ge_gap_bound`** — unconditional lower bound `gapLowerBound n ≤ A.sup id` for all `n ≥ 1` and all `n`-mark LM-rulers `A`.
2. **`LinearMultiplicityRulers.lm_diameter_attains_gap_bound_le_28`** — explicit kernel-certified LM-rulers attaining `gapLowerBound n` for all `1 ≤ n ≤ 28`.
3. **`LinearMultiplicityRulers.optimal_lm_le_28`** — full existence and global diameter optimality `OptimalLM n` for all `1 ≤ n ≤ 28`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `LinearMultiplicityRulers/Defs.lean` — shared definitions (`differenceCount`, `IsLMRuler`, `gapLowerBound`, `OptimalLM`).
- `LinearMultiplicityRulers/Core.lean` — complete machine-checked proof (`0 sorry`, `0 native_decide`).
- `LinearMultiplicityRulers.lean` — top-level library module.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
