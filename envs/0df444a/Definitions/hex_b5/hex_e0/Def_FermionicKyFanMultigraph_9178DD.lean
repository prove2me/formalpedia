-- Prove2me | Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD
-- name    : FermionicKyFanMultigraph_9178DD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T03:33:40.131216+00:00
-- url     : https://prove2.me/theorems/b5e07b0c-f031-5430-96c8-5f685b427340
-- title:
--   Core Lean 4 Definitions for Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, an
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Complete Optimality** (`ARR-2026-48EN6YYJ0D9178DD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/FermionicKyFanMultigraph.lean` ([AIRR.SCIENCE record `ARR-2026-48EN6YYJ0D9178DD`](https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean (definitions)

/-
  FermionicKyFanMultigraph.lean
  Standalone zero-Mathlib Lean 4.36.0 algebraic verification for:
    "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped
     Multigraph Reduction, Parity Coincidence Dichotomy, and
     Infinite-Family Breakdown of Quasi-Complete Optimality"
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Scope (Layer 1 — Exact Algebraic & Integer Arithmetic Kernel):
  Machine-checks all exact polynomial factorizations, general (r, a, lam)
  polynomial division and resultant norm identities, three-regime
  phase-transition inequalities, cubic root-bracketing sign bounds,
  shifted 2x2 four-corner concave-quadratic identities, Perron
  eigenvector multiplicity dichotomy arithmetic, and quantum witness
  thresholds over exact Z with 0 sorry and standard core axioms only.
-/

namespace FermionicKyFanMultigraph

/-! ### 1. Basic integer square positivity -/

/-! ### 2. Theorem 2 (Parity Coincidence Dichotomy) — Block-Multiplicity Arithmetic -/

/-! ### 3. Theorem 3 (First Inter-Block Regime 1 <= k <= L_r + r^2) — Four-Corner Algebraic Identities -/

/-! ### 4. Theorem 4 (Universal Breakdown of Quasi-Complete Optimality) — Exact Polynomial Division & Resultant Norm -/

/-- Exact cubic polynomial C_Q(r, a, lam) = 64 * det(lam*I - Q_{k_{r,a}}^{(r)}) / (2*lam + r). -/
def C_Q (r a lam : Int) : Int :=
  32 * lam * lam * lam
  - 16 * (a * r * r + r * r - 2 * r) * lam * lam
  + (6 * r * r * r * r - 12 * r * r * r + 6 * r * r - 8 * a * r * r * r * r - 8 * a * r * r * r) * lam
  + (5 * a * r * r * r * r * r * r - 6 * a * r * r * r * r * r + a * r * r * r * r
     - 4 * r * r * r * r * r * r + 7 * r * r * r * r * r - 2 * r * r * r * r - r * r * r)

/-- Exact quadratic polynomial P_S(r, a, lam) = 2*lam^2 - r*(r*a - 1)*lam - a*r^4 for S_{a,2}^{(r)}. -/
def P_S (r a lam : Int) : Int :=
  2 * lam * lam - r * (r * a - 1) * lam - a * r * r * r * r

def A_coeff (r : Int) : Int :=
  2 * r * r * (r - 1) * (3 * r + 1)

def B_coeff (r a : Int) : Int :=
  - r * r * r * (r - 1) * (3 * a * r * r + a * r + 4 * r * r - 3 * r - 1)

/-! ### 5. Theorem 5 (Quantum Witness Arithmetic) — Isotropic Exclusion & Exact Rational Spots -/

end FermionicKyFanMultigraph


