-- Prove2me | solution 1 for Auto.twistedAverageAtScale_smul_tuple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:08:47.497266+00:00
-- url     : https://prove2.me/submissions/e87ab780-d36a-44a7-a9f3-e827979c1db7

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

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (t : ℝ) (χ : ℝ → ℝ)
    (a : Fin n → ℝ) (f : Fin n → rteRealVector n → ℝ) (x : rteRealVector n) :
    Auto.rteTwistedAverageAtScale t χ (fun i y ↦ a i * f i y) x =
      (∏ i, a i) * Auto.rteTwistedAverageAtScale t χ f x := by
  unfold Auto.rteTwistedAverageAtScale
  unfold aux_rte_twistedAverageAtScale
  unfold aux_rte_twistedAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [Finset.prod_mul_distrib]
  ring
end Auto
