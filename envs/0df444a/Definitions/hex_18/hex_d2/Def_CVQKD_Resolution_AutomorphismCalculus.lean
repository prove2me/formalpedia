-- Prove2me | Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
-- name    : CVQKD_Resolution_AutomorphismCalculus
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:05.635471+00:00
-- url     : https://prove2.me/theorems/18d2ddcd-9903-5569-b7cf-3403577991f7
-- title:
--   CVQKD definitions for Resolution / AutomorphismCalculus
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.AutomorphismCalculus` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `ballMapDeriv`, `ballMapDeriv_eq_sandwich`, `ballMultiplier`, `hasFDerivAt_matrix_inverse`, `norm_ballMultiplier_sq` (5 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.AutomorphismCalculus` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/AutomorphismCalculus.lean#L13-L152

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

theorem hasFDerivAt_matrix_inverse (X : ParameterMatrix) (hX : IsUnit X) :
    HasFDerivAt (fun Y : ParameterMatrix => Y⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℂ ParameterMatrix X⁻¹ X⁻¹) X := by
  obtain ⟨u, rfl⟩ := hX
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    (hasFDerivAt_ringInverse (𝕜 := ℂ) u)

def ballMapDeriv (A Z : ParameterMatrix) : ParameterMatrix →L[ℂ] ParameterMatrix :=
  -ContinuousLinearMap.mulLeftRight ℂ ParameterMatrix
    (leftRoot A * (1 - Z * A.conjTranspose)⁻¹)
    ((1 - A.conjTranspose * Z)⁻¹ * rightRoot A)

theorem ballMapDeriv_eq_sandwich (A Z : ParameterMatrix) :
    ballMapDeriv A Z = matrixSandwichCLM
      (-(leftRoot A * (1 - Z * A.conjTranspose)⁻¹))
      ((1 - A.conjTranspose * Z)⁻¹ * rightRoot A) := by
  ext H : 1
  simp [ballMapDeriv, neg_mul]

/-- The exact holomorphic multiplier of the fractional transformation. -/
def ballMultiplier (n : ℕ) (A Z : ParameterMatrix) : ℂ :=
  ((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) *
    (1 - A.conjTranspose * Z).det⁻¹ ^ n

theorem norm_ballMultiplier_sq (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ‖ballMultiplier n A Z‖ ^ 2 = normalizingDeterminant A ^ n /
      (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ n := by
  simp only [ballMultiplier, norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_inv, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (normalizingDeterminant_pos_of_mem hA).le]
  simp only [div_eq_mul_inv, inv_pow, pow_mul]

end CVQKD.Resolution


