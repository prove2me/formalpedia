-- Prove2me | solution 1 for PositivityTheory.RgHe3.discrete_series_bound_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:34:20.711624+00:00
-- url     : https://prove2.me/submissions/cb1895a9-b7f1-4998-a5e3-be635e0b1adb

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_da.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_SquareAbsoluteBounds_DiscreteSeriesBoundOfInputs
import Theorems.hex_08.hex_f0.Thm_PositivityTheory_RgHe3_NormTraceLemmas_abs_le_of_nsq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : Comp → Parts → Cut → Ascent → Descent → IntWt → HCOf → Ident → Core := by
  intro hComp hParts hCut hAsc hDesc hInt hHCOf hId
  unfold Comp ForAlg at hComp
  unfold Parts ForAlg at hParts
  unfold Cut ForRep at hCut
  unfold Ascent ForAlg at hAsc
  unfold Descent ForAlg at hDesc
  unfold IntWt ForRep at hInt
  unfold HCOf at hHCOf
  unfold Ident ForRep at hId
  unfold Core ForRep
  intro n ε H _ _ _ ρ hU hD μ S τ J x hS hx hK hq hgap hJ hτ
  have hDer := isDerivedOn_smE hU
  have hGl := hDer.glRep
  have hIU := isInfUnitary_of_isDerivedOn hU hDer
  obtain ⟨y, ν, κ, hG, hqy⟩ := hComp n ε _ (smE ε ρ) hGl hIU μ S x hx hK hq
  obtain ⟨h1, h2, h3⟩ := hParts n ε _ (smE ε ρ) hGl hIU μ ν κ S y hG hqy
  obtain ⟨N, hN, hNcas, y', hy'N, hG'⟩ := hCut n ε H ρ hU hD ν κ S y hS hG h3
  have hsq : 0 ≤ √(2 * S) := Real.sqrt_nonneg _
  have hn3 : (0:ℝ) ≤ (n:ℝ) ^ 3 := by positivity
  have hJ0 : (0:ℝ) ≤ (J:ℝ) := by positivity
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hτ0 : 0 ≤ τ := by linarith
  have hanti : Antitone μ := by
    intro a b hab
    rcases hab.lt_or_eq with h | h
    · have := hgap a b h
      linarith
    · rw [h]
  obtain ⟨y'', hy''N, L, hy0, hyK, hHW, hcasL, hLμ⟩ :=
    hAsc n ε _ (smE ε ρ) hGl hIU N hN μ ν κ S y' hy'N hG' hanti h1 h2
  have hbd : ∀ a, |L a - μ a| ≤ √(2 * S) := fun a => by
    have := NormTraceLemmas.abs_le_of_nsq (L - μ) (2 * S) hLμ a
    simpa using this
  obtain ⟨L', V, hL'bd, hIrr, hNoD⟩ :=
    hDesc n ε _ (smE ε ρ) hGl hIU N hN μ L (2 * S) τ (√(2 * S)) J
      (fun z hz => by rw [hcasL]; exact hNcas z hz) hgap hbd hJ y'' hy''N hy0 hyK hHW
  obtain ⟨w, -, hw0, hwHW⟩ := hIrr.2.2.2
  have hLint := hInt n ε H ρ hU L' w hw0 hwHW.1
  have hgapL : ∀ a b : Fin n, a < b →
      (τ - 2 * (√(2 * S) + J) - 2 * n) + 2 * n ≤ L' a - L' b := by
    intro a b hab
    have ha := abs_le.mp (hL'bd a)
    have hb := abs_le.mp (hL'bd b)
    have := hgap a b hab
    linarith [ha.1, ha.2, hb.1, hb.2]
  have hh : 0 < τ - 2 * (√(2 * S) + J) - 2 * n := by linarith
  obtain ⟨mu, hP, hlow, hGap, hmu⟩ := hHCOf n ε L' _ hLint hh hgapL
  have hlt : (n:ℝ) ^ 3 + 2 * n + 1 < τ - 2 * (√(2 * S) + J) - 2 * n := by linarith
  have hV1 : IsKIrrHW ε (smE ε ρ) (lowK ε mu) V := by rw [hlow]; exact hIrr
  have hV2 : NoDown ε (smE ε ρ) (lowK ε mu) V := by rw [hlow]; exact hNoD
  refine ⟨mu, hP, fun a => ?_, ?_⟩
  · have e1 := hmu a
    have e2 := hL'bd a
    have e3 := abs_sub_le (mu a) (L' a) (μ a)
    linarith
  · intro H' _ _ _ σ hσ
    exact hId n ε H ρ hU mu _ hP hGap hlt V hV1 hV2 H' σ hσ
end PositivityTheory.RgHe3
