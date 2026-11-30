-- Prove2me | solution 1 for GlobalTheory.ThetaNorm.lintegral_exp_neg_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:22.762576+00:00
-- url     : https://prove2.me/submissions/660f86c2-fdf6-4477-9c9a-76c1b8708142

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm
namespace GlobalTheory.ThetaNorm
theorem _root_.solution {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∫⁻ y : Fin g → ℝ, ENNReal.ofReal (Real.exp (-2 * π * (y ⬝ᵥ Y *ᵥ y))) =
      ENNReal.ofReal (Real.sqrt (2 ^ g * Y.det))⁻¹ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.posSemidef.nonneg
  have hBt : Y = Bᵀ * B := by rw [hB]; rfl
  have hdet : Y.det = B.det ^ 2 := by rw [hBt, det_mul, det_transpose, sq]
  have hB0 : B.det ≠ 0 := by
    intro h
    have := hY.det_pos
    rw [hdet, h] at this
    simp at this
  set M := Matrix.toLin' B with hM
  have hMdet : LinearMap.det M ≠ 0 := by rw [hM, LinearMap.det_toLin']; exact hB0
  set F : (Fin g → ℝ) → ℝ := fun w => ∏ i, Real.exp (-(2 * π) * w i ^ 2) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have h1 (y : Fin g → ℝ) : Real.exp (-2 * π * (y ⬝ᵥ Y *ᵥ y)) = F (M y) := by
    rw [hBt, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hF]
    simp only [← Real.exp_sum, hM, toLin'_apply, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h1]
  have hFm : Measurable fun w => ENNReal.ofReal (F w) :=
    ENNReal.measurable_ofReal.comp hFc.measurable
  have hMm : Measurable M := (LinearMap.continuous_of_finiteDimensional M).measurable
  have hint : Integrable F := by
    rw [hF, volume_pi]
    exact Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-(2 * π) * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by positivity)
  have hval : ∫ w, F w = (Real.sqrt 2)⁻¹ ^ g := by
    rw [hF, integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-(2 * π) * t ^ 2)),
      integral_gaussian, Fintype.card_fin, ← Real.sqrt_inv]
    congr 2
    field_simp
  rw [← lintegral_map hFm hMm, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hMdet,
    lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun w => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    hval, smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _), hM, LinearMap.det_toLin', hdet,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_inv, mul_inv, mul_comm, inv_pow]
  congr 3
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by norm_num)]
end GlobalTheory.ThetaNorm
