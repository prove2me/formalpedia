-- Prove2me | solution 1 for ThreeSum.LightTernaryFixedChannelLoop.arguments_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:42:15.049704+00:00
-- url     : https://prove2.me/submissions/6b06f40a-6768-475a-83d3-cb56fd525c15

import Definitions.hex_f4.hex_45.Def_Submission_ThreeSum_LightTernaryMomentChannelStep
import Definitions.hex_a2.hex_4f.Def_Submission_ThreeSum_TernaryMomentSchedule
import Definitions.hex_2c.hex_15.Def_Submission_ThreeSum_LightTernaryFixedChannelLoop
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_61.hex_fd.Thm_ThreeSum_LightTernaryMomentChannelStep_callArgs_cost
import Theorems.hex_2e.hex_aa.Thm_ThreeSum_LightTernaryWeightedHistogram_total_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_8d.hex_2d.Thm_ThreeSum_TernaryMomentSchedule_aggregate_append
import Theorems.hex_0a.hex_f7.Thm_ThreeSum_TernaryMomentSchedule_aggregate_cons
import Theorems.hex_6a.hex_52.Thm_ThreeSum_TernaryMomentSchedule_aggregate_nil
import Theorems.hex_19.hex_7f.Thm_ThreeSum_TernaryWeightChannels_leftMoment_eval
import Theorems.hex_42.hex_20.Thm_ThreeSum_TernaryWeightChannels_powerCircuit_eval
import Theorems.hex_f3.hex_a6.Thm_ThreeSum_TernaryWeightChannels_rightMoment_eval
import Theorems.hex_b3.hex_98.Thm_ThreeSum_TernaryWeightChannels_scalarPower_eval
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightTernaryMomentChannelStep.callArgs_cost
attribute [local simp] ThreeSum.LightTernaryWeightedHistogram.total_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryMomentSchedule.aggregate_append
attribute [local simp] ThreeSum.TernaryMomentSchedule.aggregate_cons
attribute [local simp] ThreeSum.TernaryMomentSchedule.aggregate_nil
attribute [local simp] ThreeSum.TernaryWeightChannels.leftMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.powerCircuit_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.rightMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.scalarPower_eval



set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFixedChannelLoop
open Light
set_option maxHeartbeats 1500000
namespace ThreeSum.LightTernaryFixedChannelLoop
theorem _root_.solution {lim : Limits} {loc μ : ℕ→ℤ} (vals : List ℤ)
    (hloc : ∀ i<vals.length, loc i=frame vals i) :
    (∀ e∈arguments vals.length, e.Safe lim ⟨loc,μ⟩) ∧
      (arguments vals.length).map (·.val ⟨loc,μ⟩)=vals := by
  have hv : LightTernaryMomentChannelStep.values (List.range vals.length) vals=vals := by
    apply List.ext_getElem (by simp [LightTernaryMomentChannelStep.values])
    intro i hi hi'
    simp only [LightTernaryMomentChannelStep.values,List.getElem_map,List.getElem_range,frame]
    exact List.getD_eq_getElem _ _ hi'
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    simp [v,Expr.Safe]
  · calc
      _=LightTernaryMomentChannelStep.values (List.range vals.length) vals := by
        simp only [arguments,LightTernaryMomentChannelStep.callArgs,
          LightTernaryMomentChannelStep.values,List.map_map,Function.comp_def,v,Expr.val]
        apply List.map_congr_left
        intro i hi
        exact hloc i (List.mem_range.mp hi)
      _=vals := hv
end ThreeSum.LightTernaryFixedChannelLoop
