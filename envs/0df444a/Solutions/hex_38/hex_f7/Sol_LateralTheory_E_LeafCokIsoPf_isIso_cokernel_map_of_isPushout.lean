-- Prove2me | solution 1 for LateralTheory.E.LeafCokIsoPf.isIso_cokernel_map_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:52.431299+00:00
-- url     : https://prove2.me/submissions/9d5fde86-1135-4ebf-a34a-c8afb140310a

import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Definitions.hex_7e.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafCokIsoPf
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
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LeafCokIsoPf
namespace LateralTheory.E.LeafCokIsoPf
theorem _root_.solution {C : Type*} [Category C] [HasZeroMorphisms C]
    {K' L' K L : C} (a : K' ⟶ L') (u : K' ⟶ K) (v : L' ⟶ L) (b : K ⟶ L)
    [HasCokernel a] [HasCokernel b] (w : a ≫ v = u ≫ b) (h : IsPushout a u v b) :
    IsIso (cokernel.map a b u v w) := by
  let φ : L ⟶ cokernel a := h.desc (cokernel.π a) 0 (by simp)
  have hφ : b ≫ φ = 0 := h.inr_desc _ _ _
  refine ⟨⟨cokernel.desc b φ hφ, ?_, ?_⟩⟩
  · ext
    simp [φ]
  · ext
    simp only [cokernel.π_desc_assoc, Category.comp_id]
    apply h.hom_ext
    · simp [φ]
    · simp [reassoc_of% hφ]
end LateralTheory.E.LeafCokIsoPf
