-- Prove2me | Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
-- name    : CVQKD_Purification_Vectorization
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:38.215003+00:00
-- url     : https://prove2.me/theorems/89a101df-a3c3-589a-98d0-b81dce9b9383
-- title:
--   CVQKD definitions for Purification / Vectorization
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.Vectorization` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal occupation-basis vectorization. These finite algebraic identities do not identify a mixed invariant state with an invariant vector. Specifically, it provides `canonicalMatrix`, `canonicalMatrix_posSemidef`, `canonicalMatrix_sq`, `vec`, `vecRankOne`, `vec_apply` (6 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.Vectorization` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/Vectorization.lean#L13-L81

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
namespace CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Input/AB index first, canonical-copy index second. -/
def vec (C : Matrix I I ℂ) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 (fun ab => C ab.1 ab.2)

/-- Literal matrix of the unnormalised rank one of the vectorized matrix. -/
def vecRankOne (C : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  fun ab cd => C ab.1 ab.2 * conj (C cd.1 cd.2)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem vec_apply (C : Matrix I I ℂ) (a b : I) : vec C (a,b) = C a b := rfl

/-- The unique positive square root, including the zero and singular cases. -/
def canonicalMatrix (r : Matrix I I ℂ) : Matrix I I ℂ := CFC.sqrt r

theorem canonicalMatrix_posSemidef (r : Matrix I I ℂ) :
    (canonicalMatrix r).PosSemidef := (CFC.sqrt_nonneg r).posSemidef

theorem canonicalMatrix_sq {r : Matrix I I ℂ} (hr : r.PosSemidef) :
    canonicalMatrix r * canonicalMatrix r = r := by
  exact CFC.sqrt_mul_sqrt_self r hr.nonneg

end CVQKD.Purification


