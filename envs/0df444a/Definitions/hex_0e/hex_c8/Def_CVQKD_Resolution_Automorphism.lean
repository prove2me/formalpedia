-- Prove2me | Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
-- name    : CVQKD_Resolution_Automorphism
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:28.202329+00:00
-- url     : https://prove2.me/theorems/0ec838c7-c6ed-5af9-a0f8-e34dde65dcc5
-- title:
--   CVQKD definitions for Resolution / Automorphism
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.Automorphism` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `ballMap`, `ballMap_zero`, `inverse_intertwining`, `leftDefect_inv_intertwining` (4 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.Automorphism` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Automorphism.lean#L9-L264

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock

/-- The concrete matrix-ball fractional transformation. -/
def ballMap (A Z : ParameterMatrix) : ParameterMatrix :=
  A - leftRoot A * Z * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A

theorem inverse_intertwining (X Y T : ParameterMatrix)
    (hX : IsUnit X) (hY : IsUnit Y) (h : X * T = T * Y) :
    X⁻¹ * T = T * Y⁻¹ := by
  let := hX.invertible
  let := hY.invertible
  apply (Matrix.inv_mul_eq_iff_eq_mul_of_invertible _ _ _).mpr
  rw [← mul_assoc, h, mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

theorem leftDefect_inv_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (leftDefect A)⁻¹ * A = A * (rightDefect A)⁻¹ := by
  apply inverse_intertwining _ _ _ hA.isUnit
  · have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
    simpa [matrixBall, rightDefect] using h.isUnit
  · dsimp [leftDefect, rightDefect]
    noncomm_ring

@[simp] theorem ballMap_zero (A : ParameterMatrix) : ballMap A 0 = A := by
  simp [ballMap]

end CVQKD.Resolution


