-- Prove2me | solution 1 for Auto.aux_naturalVariationSeminorm_mono_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:03:41.780367+00:00
-- url     : https://prove2.me/submissions/13356688-d0fa-43d8-9063-5bcd034ae479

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
public import Theorems.hex_29.hex_27.Thm_Auto_ennreal_chain_rpow_mono_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r : ℝ} (hr : 2 ≤ r) :
    naturalVariationSeminorm a r ≤ naturalVariationSeminorm a 2 := by
  unfold naturalVariationSeminorm
  apply iSup_le
  intro J
  apply iSup_le
  intro N
  exact le_iSup_of_le J (le_iSup_of_le N
    (ennreal_chain_rpow_mono_two a N.1 hr))
end Auto
