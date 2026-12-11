-- Prove2me | Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
-- name    : HadamardRenyiCore_996SP0
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T16:32:46.71395+00:00
-- url     : https://prove2.me/theorems/f5e7ab2a-521e-5f11-87d5-64cb68346956
-- title:
--   Core Lean 4 Definitions for Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetriz
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Phase Transition at alpha_c(N)** (`ARR-2026-0HWK09032Q996SP0`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HadamardRenyiCore.lean` ([AIRR.SCIENCE record `ARR-2026-0HWK09032Q996SP0`](https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean (definitions)

/-
  HadamardRenyiCore.lean
  Standalone Lean 4.36.0 (zero Mathlib, zero sorry, zero grind, zero custom axioms)
  machine-checked algebraic kernel for Frontier F6:
  "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices:
   Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the
   Anomalous First-Order Phase Transition at alpha_c(N)"
  Author: Lluis Eriksson (editor@airr.science), AIRR.SCIENCE
-/

namespace HadamardRenyiCore

/-! ### Private algebraic helper lemmas -/

/-! ### 1. Exact Quartic Hermite Certificate (Lemma 2.1, alpha = 2) -/

/-- Exact Hermite quadratic majorant Q_{2,M,b}(u) for u^4 on [0, M]. -/
def hermiteQuad (M b u : Int) : Int :=
  (M * M + 2 * (b * M) + 3 * (b * b)) * (u * u)
  - 2 * b * ((M + b) * (M + b)) * u
  + (b * b) * (M * (M + 2 * b))

/-! ### 2. Universal Leading-Term, Tail-Height, and Ellipse Completion Identities -/

/-! ### 3. Exact Mobius-in-w Symmetrization Determinant & Endpoint Factorization (Theorem 3.1) -/

/-! ### 4. Exact v_+(N) Collision Probability, N=2 Bound, and Universal 1D Bernstein Identity (Theorem 4.1) -/

/-- Exact Bernstein polynomial coefficients (scaled by 3) of the universal 1D Landau-Pollak identity. -/
def bernB0 (s : Int) : Int := 12 * (s * s * s) + 60 * (s * s) + 48 * s - 24
def bernB1 (s : Int) : Int := 6 * (s * s * s) + 42 * (s * s) + 40 * s - 8
def bernB2 (s : Int) : Int := 4 * (s * s * s) + 28 * (s * s) + 32 * s
def bernB3 (s : Int) : Int := 3 * (s * s * s) + 21 * (s * s) + 24 * s

/-! ### 5. Double-Root Cancellation & Rational Decoupling Weight Positivity (Theorems 5.1 & 6.1) -/

end HadamardRenyiCore


