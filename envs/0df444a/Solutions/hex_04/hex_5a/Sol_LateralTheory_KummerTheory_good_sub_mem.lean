-- Prove2me | solution 1 for LateralTheory.KummerTheory.good_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:39.321175+00:00
-- url     : https://prove2.me/submissions/f76d0347-7ee4-41c3-9c13-3276aa486551

import Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
import Definitions.hex_8f.hex_fb.Def_Development_EtaleCohomology_KummerTheory_PlaceResGoodPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open IsLocalRing
open LateralTheory LateralTheory.KummerTheory
attribute [local instance] Ideal.Quotient.field
variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : LocalSubring K)
namespace LateralTheory.KummerTheory
theorem _root_.solution (hA : PlaceGood k K A) (a : K) (ha : a ∈ A.toSubring) :
    ∃ c : k, (⟨a - algebraMap k K c, sub_mem ha (hA.1 c)⟩ : A.toSubring) ∈ maximalIdeal A.toSubring := by
  obtain ⟨c, hc⟩ := hA.2 a ha
  refine ⟨c, ?_⟩
  rcases hc with h | h
  · have : (⟨a - algebraMap k K c, sub_mem ha (hA.1 c)⟩ : A.toSubring) = 0 := by
      ext; simp [h]
    rw [this]; exact zero_mem _
  · rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    apply h
    have hK : (a - algebraMap k K c) * (w : K) = 1 := by
      simpa using congrArg (fun z : A.toSubring => (z : K)) hw
    rw [inv_eq_of_mul_eq_one_right hK]; exact w.2
end LateralTheory.KummerTheory
