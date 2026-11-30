-- Prove2me | solution 1 for Auto.aux_aToLambda.rawShear_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:27:32.027721+00:00
-- url     : https://prove2.me/submissions/15cb1548-569b-4dff-938e-b8c8aa206616

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_8e.hex_3c.Thm_Auto_aux_aToLambda_rawShear_det_sq
public import Theorems.hex_f1.hex_f0.Thm_Auto_aux_aToLambda_rawShear_det_abs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (i : Fin n) :
    MeasurePreserving (rawShearLinearEquiv i) volume volume := by
  let e := rawShearLinearEquiv i
  let E : RealVector n ≃L[ℝ] RealVector n := e.toContinuousLinearEquiv
  change MeasurePreserving E volume volume
  have hdet : LinearMap.det (E.toContinuousLinearMap : RealVector n →ₗ[ℝ] RealVector n) ≠ 0 := by
    have hsq : LinearMap.det
        (E.toContinuousLinearMap : RealVector n →ₗ[ℝ] RealVector n) ^ 2 = 1 := by
      simpa [E, e] using rawShear_det_sq i
    intro hz
    rw [hz] at hsq
    norm_num at hsq
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := (E.toContinuousLinearMap : RealVector n →ₗ[ℝ] RealVector n)) hdet
  have habs : |LinearMap.det (E.toContinuousLinearMap : RealVector n →ₗ[ℝ] RealVector n)| = 1 := by
    simpa [E, e] using rawShear_det_abs i
  have hscale : ENNReal.ofReal |(LinearMap.det
      (E.toContinuousLinearMap : RealVector n →ₗ[ℝ] RealVector n))⁻¹| = 1 := by
    rw [abs_inv, habs]
    norm_num
  refine ⟨E.continuous.measurable, ?_⟩
  rw [hscale] at hmap
  simpa using hmap
end Auto.aux_aToLambda
