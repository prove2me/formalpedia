-- Prove2me | Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
-- name    : LrsStructureRecoveryCert_82EB3N
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T00:09:57.561397+00:00
-- url     : https://prove2.me/theorems/ecbedf20-9ae8-525f-aedf-c4ac27a6273b
-- title:
--   Core Lean 4 Definitions for Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Cert
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Codes** (`ARR-2026-4YX2XNQ4V782EB3N`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/LrsStructureRecoveryCert.lean` ([AIRR.SCIENCE record `ARR-2026-4YX2XNQ4V782EB3N`](https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean (definitions)

/-
  LrsStructureRecoveryCert.lean
  Paper M4-1b: Exact Finite-Field Overbeck Frobenius-Shift Distinguishers,
  Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for
  Linearized Reed-Solomon Codes (extending arXiv:2611.34835v1).

  20 constructive Lean 4.36.0 theorems.
  Zero sorry, zero grind, zero Classical.choice, zero warnings (-DwarningAsError=true).
-/

namespace LrsStructureRecovery

/-- Abstract truncated skew norm N_i(a) over a commutative ring/monoid with an
    endomorphism sigma : Nat -> Int -> Int (modeled via iterated application). -/
def iterFrob (f : Int → Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => f (iterFrob f n x)

def skewNorm (f : Int → Int) (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => skewNorm f a n * iterFrob f n a

end LrsStructureRecovery


