-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.standardKType_of_centralChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:07:42.721086+00:00
-- url     : https://prove2.me/submissions/20fd67bf-96ad-4bbb-a61a-ad39529b10bb

import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_9b.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_HcVOfCentralChar
import Definitions.hex_58.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StandardKTypeOfCentralChar
import Theorems.hex_cf.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_scalar_genSub
import Theorems.hex_88.hex_a1.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli__136ed77bdf04
import Theorems.hex_04.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliC_central
import Theorems.hex_09.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_hcV_of_centralChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) (hCC : CentralCharStatement n) : LowestKTypeEulerTensorStandard n := by
  intro ε lam h H _ _ _ σ D E V hσ hD hV hcas hVK hint hanti hgap hp hq f hf

  have hcV : ∀ ω : ℂ, ∀ y ∈ V, Capelli.capelliC E ω y = (∏ t, (ω + ((thV lam t : ℝ) : ℂ))) • y :=
    fun ω y hy => hcV_of_centralChar n hCC ε lam h H σ D E V hσ hD hV hcas hVK hint hanti hgap hp hq ω y hy
  exact prodShift_eeV_of_capelli' E hD.glRep (thV lam) (genSub E V)
    (fun ω => scalar_genSub E _ (fun a b => Capelli.capelliC_central E hD.glRep ω a b) _ V (hcV ω)) f hf
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
