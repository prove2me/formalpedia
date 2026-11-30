-- Prove2me | solution 1 for ExoticMean.Counterexample.inputOne_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:30.265167+00:00
-- url     : https://prove2.me/submissions/09d0848f-5fb6-4c42-ab54-b53561ae1422

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_3b.hex_38.Thm_ExoticMean_linfty_norm_le


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
namespace ExoticMean.Counterexample
theorem _root_.solution : ‖inputOne‖ ≤ 1 := by
  apply linfty_norm_le inputOne (by norm_num)
  filter_upwards [linftyConst_ae muPlus 1] with r hr
  simp [inputOne, hr]
end ExoticMean.Counterexample
