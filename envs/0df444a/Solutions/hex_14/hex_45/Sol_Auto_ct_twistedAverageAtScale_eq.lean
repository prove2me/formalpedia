-- Prove2me | solution 1 for Auto.ct_twistedAverageAtScale_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:23:10.353142+00:00
-- url     : https://prove2.me/submissions/40563187-f8c1-440d-bfcf-38802e60c6ca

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
public import Theorems.hex_65.hex_d6.Thm_Auto_ct_scaled_kernel_ae_eq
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
namespace Auto
theorem _root_.solution {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : Fin n → Auto.ctRealVector n → ℝ) :
    Auto.ctTwistedAverageAtScale t
      Auto.ctUnitIntervalKernel f =
      Auto.rteTwistedAverageAtScale t unitIntervalKernel f := by
  funext x
  unfold Auto.ctTwistedAverageAtScale
  unfold Auto.aux_ct_twistedAverageAtScale
    Auto.aux_ct_twistedAverage
  unfold Auto.rteTwistedAverageAtScale
  unfold aux_rte_twistedAverageAtScale aux_rte_twistedAverage
  apply integral_congr_ae
  filter_upwards [ct_scaled_kernel_ae_eq t ht] with s hs
  rw [hs]
  simp only [Auto.ctCoordinateAxis]
end Auto
