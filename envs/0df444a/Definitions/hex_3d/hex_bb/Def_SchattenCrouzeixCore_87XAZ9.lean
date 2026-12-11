-- Prove2me | Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9
-- name    : SchattenCrouzeixCore_87XAZ9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T12:43:05.75442+00:00
-- url     : https://prove2.me/theorems/3dbb2d76-5e04-5cf2-8c23-4e0d1c4db52f
-- title:
--   Core Lean 4 Definitions for Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Double-Layer Trace Bounds** (`ARR-2026-0CWGGAA55A87XAZ9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SchattenCrouzeixCore.lean` ([AIRR.SCIENCE record `ARR-2026-0CWGGAA55A87XAZ9`](https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean (definitions)

/-
  SchattenCrouzeixCore.lean
  Standalone Lean 4.36.0 formalization (zero sorry, zero grind, zero custom axioms,
  zero external dependencies, -DwarningAsError=true) of the exact algebraic and inequality
  core of:
    "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition:
     Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases,
     and Double-Layer Trace Bounds"

  All rational identities and inequalities are formalized in exact denominator-cleared
  integer/natural arithmetic (Z / N), equivalent over Q by clearing positive denominators
  and extending to R by continuity.
-/

namespace SchattenCrouzeix

-- ============================================================================
-- Section 1: Elementary Int Helpers
-- ============================================================================

-- ============================================================================
-- Section 2: Odd-Even Clifford Parity Staircase (Theorem 2.1)
-- ============================================================================

/-- Theorem 2.1(a): Exact weak majorization partial-sum identity for s^(n) = (2,...,2,[1],0,...,0).
    For every n >= 1 and 0 <= k <= n, the partial sum of the top k entries of s^(n)
    equals exactly min(2*k, n). -/
def extremalPrefixSum (n k : Nat) : Nat :=
  let m := n / 2
  let rem := n % 2
  if k ≤ m then
    2 * k
  else if k ≤ m + rem then
    2 * m + (k - m)
  else
    2 * m + rem

-- ============================================================================
-- Section 3: Universal 2x2 Conformal Majorization Identities (Theorem 3.1)
-- ============================================================================

-- ============================================================================
-- Section 4: Critical Hilbert-Schmidt Phase Transition at q_c = 2 (Theorem 4.1)
-- ============================================================================

-- ============================================================================
-- Section 5: Double-Layer Trace Bound Identities (Theorem 5.1)
-- ============================================================================

end SchattenCrouzeix


