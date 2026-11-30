-- Prove2me | solution 1 for Auto.schwartz_eq_zero_of_eLpNorm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:09:30.941603+00:00
-- url     : https://prove2.me/submissions/d5e71b21-a65e-4a67-a198-dd2efbeb8470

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
theorem _root_.solution {n : ℕ}
    (f : SchwartzMap (rteRealVector n) ℝ) (p : ℝ≥0∞) (hp : p ≠ 0)
    (h : eLpNorm f p volume = 0) : f = 0 := by
  ext x
  have hae : (f : rteRealVector n → ℝ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp).mp h
  exact congrFun (Continuous.ae_eq_iff_eq volume f.continuous continuous_zero |>.mp hae) x
end Auto
