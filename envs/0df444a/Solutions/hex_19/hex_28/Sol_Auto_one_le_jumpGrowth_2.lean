-- Prove2me | solution 2 for Auto.one_le_jumpGrowth
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T02:13:00.629904+00:00
-- url     : https://prove2.me/submissions/6f9890ea-fcdc-41f9-ba76-baeb54c41428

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

theorem solution {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) :
    1 ≤ jumpGrowth n J := by
  unfold jumpGrowth
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_le : -(n : ℝ) + 2 ≤ 0 := by linarith
  have hpow : (2 : ℝ) ^ (-(n : ℝ) + 2) ≤ 1 := by
    calc (2 : ℝ) ^ (-(n : ℝ) + 2)
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 1 := Real.rpow_zero 2
  exact Real.one_le_rpow hJ1 (by linarith)
