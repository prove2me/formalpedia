-- Prove2me | solution 1 for Auto.RawStability.aux_endpointLpCMLM_raw_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:15:58.035945+00:00
-- url     : https://prove2.me/submissions/2c0c978e-29e0-4a85-9088-1b986d1749fa

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_ab.hex_08.Thm_Auto_RawStability_aux_rawAverageLpCMLM_raw_ae
public import Theorems.hex_ee.hex_17.Thm_Auto_RawStability_aux_packDifferenceCMLM_coeFn_ae_of_forall
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.RawStability
namespace Auto.RawStability
theorem _root_.solution
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (m : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n))) :
    ((aux_endpointLpCMLM p hp_top hsum t htpos m :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
      fun z ↦ complexTwistedAverageAtScale (t z.1.succ) unitIntervalKernel
        (fun i x ↦ m i x) z.2 -
        complexTwistedAverageAtScale (t z.1.castSucc) unitIntervalKernel
          (fun i x ↦ m i x) z.2 := by
  unfold aux_endpointLpCMLM
  refine aux_packDifferenceCMLM_coeFn_ae_of_forall
    (fun k ↦ aux_averageAtScaleLpCMLM p hp_top hsum t htpos k) m
    (fun k x ↦ complexTwistedAverageAtScale (t k) unitIntervalKernel
      (fun i y ↦ m i y) x) ?_
  intro k
  simpa [aux_averageAtScaleLpCMLM, complexTwistedAverageAtScale] using
    (aux_rawAverageLpCMLM_raw_ae p hp_top hsum
      (scaleKernel (t k) unitIntervalKernel)
      (aux_scaleKernel_unitInterval_integrable (htpos k))
      (aux_scaleKernel_unitInterval_nonneg (htpos k)) m)
end Auto.RawStability
