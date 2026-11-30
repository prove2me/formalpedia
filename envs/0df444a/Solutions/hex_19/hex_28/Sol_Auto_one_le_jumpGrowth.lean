-- Prove2me | solution 1 for Auto.one_le_jumpGrowth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:12:21.907287+00:00
-- url     : https://prove2.me/submissions/a40c9f83-6d83-417b-8d7e-c9d00626dbfa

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
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) :
    1 ≤ jumpGrowth n J := by
  unfold jumpGrowth
  apply Real.one_le_rpow
  · exact_mod_cast (show 1 ≤ J by omega)
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (2 : ℝ) ^ (-(n : ℝ) + 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith
end Auto
