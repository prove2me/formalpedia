-- Prove2me | Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7
-- name    : FiniteFreeRootGapsCore_94PAR7
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T01:10:43.169414+00:00
-- url     : https://prove2.me/theorems/672b22ff-cc68-5b22-9560-5b22ecdd86f6
-- title:
--   Core Lean 4 Definitions for Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythago
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Compression** (`ARR-2026-05GATB396D94PAR7`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/FiniteFreeRootGapsCore.lean` ([AIRR.SCIENCE record `ARR-2026-05GATB396D94PAR7`](https://airr.science/papers/ARR-2026-05GATB396D94PAR7/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean (definitions)

/-
  FiniteFreeRootGapsCore.lean
  Constructive Lean 4.36.0 formalization (zero sorry, zero grind, zero custom axioms,
  zero external dependencies) of the exact algebraic and inequality core of:
  "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4
   Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Compression"

  All rational identities and inequalities are formulated in exact denominator-cleared
  integer arithmetic (Z / N), which is equivalent over Q by clearing positive denominators
  and extends to R by continuity.
-/

namespace FiniteFreeRootGaps

-- ============================================================================
-- Section 1: Elementary Int Helpers
-- ============================================================================

-- ============================================================================
-- Section 2: Degree-2 and Degree-3 Additive Pythagorean Laws (Theorem 2)
-- ============================================================================

-- ============================================================================
-- Section 3: Degree-2 & Degree-3 Multiplicative Laws (Theorem 3)
-- ============================================================================

-- ============================================================================
-- Section 4: Finite Free Heat-Flow Telescoping & Dyson Rate Bounds (Theorem 4)
-- ============================================================================

/-- Transparent exact fraction for certifying the telescoping Coulomb sum
    sum_{k=1}^n 1/(k*(k+1)) = n/(n+1) = 1 - 1/(n+1). -/
structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq

def qAdd (x y : QPos) : QPos :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩

def qEq (x y : QPos) : Prop :=
  x.num * y.den = y.num * x.den

def coulombSumQ : Nat → QPos
  | 0 => ⟨0, 1⟩
  | n + 1 => qAdd (coulombSumQ n) ⟨1, (n + 1) * (n + 2)⟩

-- ============================================================================
-- Section 5: Exact Counterexamples (d = 4, d = 5) & Universal Sturm Failure
-- ============================================================================

end FiniteFreeRootGaps


