-- Prove2me | Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991
-- name    : NonAbelianFourierCoxeterRicci_8W0991
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T00:52:25.293088+00:00
-- url     : https://prove2.me/theorems/d6b32fde-3cdd-53d0-8236-418b1e2ed255
-- title:
--   Core Lean 4 Definitions for Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter W
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Additivity, and the Kleinian SU(2)-SO(3) Dichotomy** (`ARR-2026-0Q3GXEYZ2G8W0991`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/NonAbelianFourierCoxeterRicci.lean` ([AIRR.SCIENCE record `ARR-2026-0Q3GXEYZ2G8W0991`](https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean (definitions)

/-
  NonAbelianFourierCoxeterRicci.lean
  Standalone zero-Mathlib (Init-only) Lean 4.36.0 formalization for Cycle 13
  (ARR-2026-0Q3GXEYZ2G8W0991 v1, release v1.0.1):
  "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers:
   Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature,
   Rank-2 Plane Additivity, and the Kleinian SU(2)-SO(3) Dichotomy"

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  Compiled with: lean -DwarningAsError=true lean/NonAbelianFourierCoxeterRicci.lean
  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

namespace NonAbelianFourierCoxeterRicci

/-! ## Section 1: Non-Abelian Fourier Cocycle Polarization & Crossed-Product 1-Cocycle Parity -/

/-! ## Section 2: Dyer-Bjorner Biconvexity & Exact Rank-2 Plane Additivity Law for Coxeter Groups -/

/-- Numerator `2 * (k - 1) * (m - k)` of the rank-2 plane contribution `2(k-1)(m-k)/m`. -/
def planeNum (m k : Nat) : Nat := 2 * (k - 1) * (m - k)

/-! ## Section 3: Exact Gram-Matrix SOS Proofs for Kleinian `SU(2)` Survivors & Obstructions -/

end NonAbelianFourierCoxeterRicci


