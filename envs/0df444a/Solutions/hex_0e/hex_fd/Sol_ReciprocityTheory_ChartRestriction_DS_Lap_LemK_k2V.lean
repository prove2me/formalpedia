-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:32:22.361151+00:00
-- url     : https://prove2.me/submissions/08234b54-4caf-43f0-844f-59d990de194a

import Definitions.hex_86.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolPowerDetDiag
import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_f5.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeLink
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_90.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2V
import Theorems.hex_eb.hex_9b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__sA_56aee1ca0e0e
import Theorems.hex_0b.hex_47.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sA_5b655503eae4
import Theorems.hex_69.hex_de.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sES_df1cf8594020
import Theorems.hex_a1.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_sA_comm_sES
import Theorems.hex_48.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_sA_isKRel
import Theorems.hex_cc.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_LowestWeightLiftLemmas_lift_highestWeightVector
import Theorems.hex_06.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2vLink
import Theorems.hex_34.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2vM
import Theorems.hex_97.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lift_highestWeightVector
import Theorems.hex_7f.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_tensor_lift
import Theorems.hex_05.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_trace
import Theorems.hex_73.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_vector_exists
import Theorems.hex_0d.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sA_comm_sES
import Theorems.hex_da.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sA_isKRel
import Theorems.hex_fc.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sT_sES
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : EigenspaceWeightConeStandard n := by
  intro ε lam h H _ _ _ σ D E V s hσ hD hV hc hVK hint hanti hgap hp hq
  obtain ⟨T, μ, ι, hμ, hιK, hcoef⟩ := k2vLink n ε lam h H σ D E V hσ hD hV hc hVK hint hanti hgap hp hq
  obtain ⟨hEM, hlow, hwt, hgen⟩ := k2vM lam μ hμ
  have hVst := hV.2.1
  have : FiniteDimensional ℂ V := hV.1
  have hw0 := lowestKType_vector_exists ε lam σ D E V hσ hD hV T ι hιK
  have hU := isInfUnitary_of_isDerivedOn hσ hD
  have hU' : ∀ a b, ε a = ε b → ∀ x y : D, ⟪E a b x, y⟫_ℂ = ⟪x, E b a y⟫_ℂ := by
    intro a b hab x y
    rw [hU a b x y, adjSign, if_pos hab, one_mul]
  have hℓ : ∀ (a : Fin n) (v w : V), (w : D) = E a a v →
      submoduleEvaluationFunctional V (ι.symm T.w) w = ((lowK ε lam a : ℝ) : ℂ) * submoduleEvaluationFunctional V (ι.symm T.w) v := by
    intro a v w hw
    have e1 : submoduleEvaluationFunctional V (ι.symm T.w) w = ⟪((ι.symm T.w : V) : D), (w : D)⟫_ℂ := rfl
    have e2 : submoduleEvaluationFunctional V (ι.symm T.w) v = ⟪((ι.symm T.w : V) : D), (v : D)⟫_ℂ := rfl
    rw [e1, e2, hw, ← hU' a a rfl, hw0.1 a, inner_smul_left, Complex.conj_ofReal]
  refine lowestKType_tensor_lift ε lam s hanti E (genSub E V) (eMM μ) (phiMM μ) hEM hlow hwt hgen (sT E V)
    (sθ V (eMM μ) (phiMM μ) (submoduleEvaluationFunctional V (ι.symm T.w))) (sES V) (sA ε E V hVst)
    (sA_isKRel ε E V hVst hD.glRep) (sT_sES E V) (sθ_sES V _ _ _)
    (fun a b hab => sA_comm_sES ε E V hVst a b hab) ?_ ?_ ?_
  · intro a x
    exact sθ_sA ε E V hVst (eMM μ) hEM (phiMM μ) (lam + rho n) (lowK ε lam) hwt (submoduleEvaluationFunctional V (ι.symm T.w)) hℓ a x
  · intro W hW hθ
    exact lowestKType_trace ε lam h H σ D E V hσ hD hV hc hVK hint hanti hgap hp hq T μ ι hμ hιK hcoef W hW hθ
  · intro μ' f hf hk
    exact lift_highestWeightVector ε E V hVst hD.glRep hU' μ' f hf hk
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
