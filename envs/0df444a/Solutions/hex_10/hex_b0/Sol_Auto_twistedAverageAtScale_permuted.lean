-- Prove2me | solution 1 for Auto.twistedAverageAtScale_permuted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:13:02.056148+00:00
-- url     : https://prove2.me/submissions/2907124a-e6fa-404e-9b88-0b2b729a68b5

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
public import Theorems.hex_c4.hex_c2.Thm_Auto_permuted_product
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
theorem _root_.solution {n : ℕ} (π : Equiv.Perm (Fin n))
    (t : ℝ) (χ : ℝ → ℝ) (f : Fin n → SchwartzMap (rteRealVector n) ℝ)
    (x : rteRealVector n) :
    Auto.rteTwistedAverageAtScale t χ
        (fun i y ↦ permutedSchwartz π f i y) (coordinatePerm π x) =
      Auto.rteTwistedAverageAtScale t χ (fun i y ↦ f i y) x := by
  unfold Auto.rteTwistedAverageAtScale
  unfold aux_rte_twistedAverageAtScale
  unfold aux_rte_twistedAverage
  apply integral_congr_ae
  filter_upwards [] with s
  simpa only [coordinateAxis] using congrArg (fun q : ℝ ↦ t⁻¹ * χ (t⁻¹ * s) * q)
    (permuted_product π f x s)
end Auto
