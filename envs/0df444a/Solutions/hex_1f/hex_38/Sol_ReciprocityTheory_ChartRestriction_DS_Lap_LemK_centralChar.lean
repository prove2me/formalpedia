-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.centralChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:52.757079+00:00
-- url     : https://prove2.me/submissions/e65acaab-3854-41a4-b857-e53cc1f5e480

import Definitions.hex_9b.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_HcVOfCentralChar
import Definitions.hex_3b.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CapQdet
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_96.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopCap
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_e4.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CentralChar
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0b.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qh27_smooth_on_group_sum__6121d826b00c
import Theorems.hex_bf.hex_f4.Thm_P2M_UpperTheory_Reformulated_B_Qi25_sum__8f7927b3f793
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_ea.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_capelliQdet
import Theorems.hex_de.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_gapCentral
import Theorems.hex_13.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_mu
import Theorems.hex_11.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isPsiFor_psiM
import Theorems.hex_4b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiCapelli
import Theorems.hex_b6.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_capelli_data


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
theorem _root_.solution (n : ℕ) : CentralCharStatement n := by
  intro ε lam h H _ _ _ σ D E V hσ hD hV hcas hVK hint hanti hgap hp hq ω y hy
  obtain ⟨hg, hnpq, h8, -⟩ := gapCentral n ε lam h hgap
  have hlam : S7.IsHCParam lam := ⟨hanti, hint⟩
  obtain ⟨T⟩ := HW.kType_exists ε lam hlam
  obtain ⟨μ, hμ⟩ := S7.exists_mu hlam
  have hq0 : 1 ≤ S7.q0 ε := le_min hp hq
  have hP := (S7.isPsiFor_psiM ε lam h T μ hlam hμ hg hq0
    (by unfold S7.q0; push_cast; exact h8)).1
  have hstd : StdGap ε lam := ⟨hanti, h, hg, hnpq⟩
  have hV0 : V ≠ ⊥ := by
    obtain ⟨w, hw, hw0, -⟩ := hV.2.2.2
    intro hb
    rw [hb] at hw
    exact hw0 ((Submodule.mem_bot ℂ).1 hw)
  have key := capelli_data hstd hσ hD hV hcas hVK hV0 hP
    (fun Y g hg' => S7.psiCapelli (n := n) ε lam T μ hμ Y g hg') (ω - ((n : ℂ) - 1) / 2) y hy
  rw [sub_add_cancel] at key
  rw [capelliQdet.1 (Module.End ℂ D) n E ω, key, capelliQdet.{0}.2]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
