-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.Wv_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:46:48.897369+00:00
-- url     : https://prove2.me/submissions/8889a942-705d-46b2-aee5-5ec1c8ed030b

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
import Theorems.hex_7d.hex_56.Thm_CompanionTheory_D_gk_RF_atV_addC
import Theorems.hex_0f.hex_af.Thm_CompanionTheory_D_gk_RF_atV_smulC
import Theorems.hex_4c.hex_3a.Thm_CompanionTheory_D_gk_RF_atV_zero
import Theorems.hex_c6.hex_ce.Thm_CompanionTheory_D_gk_RF_Lowers_add
import Theorems.hex_2b.hex_37.Thm_CompanionTheory_D_gk_RF_Lowers_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (v : InfinitePlace I.F) {ι : Type} (w : ι → Fin I.n → I.E) :
    Submodule.span ℂ (Set.range fun i => atV I v (w i)) = Wv I (Submodule.span I.E (Set.range w)) v := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨w i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [atV_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [atV_addC]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [atV_smulC]; exact Submodule.smul_mem _ _ ha
end CompanionTheory.D.gk.RF
