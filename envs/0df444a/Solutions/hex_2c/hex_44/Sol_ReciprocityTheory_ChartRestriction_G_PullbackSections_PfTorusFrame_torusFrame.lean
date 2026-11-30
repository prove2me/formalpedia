-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame.torusFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:53:06.26916+00:00
-- url     : https://prove2.me/submissions/6e160125-86d9-43f8-9ad1-0627d0c9dffb

import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_c3.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupSec
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_1f.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfRsmulRight
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
import Theorems.hex_d0.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTorusFrame_l2_norm_fundamental_domain
import Theorems.hex_fe.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTorusFrame_card_idx
import Theorems.hex_2d.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTorusFrame_finrank_eq
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9f.hex_56.Thm_Formalism_L2_Pj_DatLin_two_card
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7c.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_re_Hf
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
theorem _root_.solution (hTM : TorusMatchSt) (hHm : UnitHmSt) : TorusFrameSt := by
  intro D T h j hj σ hσ k xf hort
  obtain ⟨W, Wu, A, L, hpins⟩ := hTM D T h j hj σ hσ k xf hort
  have hφ := hpins.1
  have hH := hpins.2.1
  have hθ := hpins.2.2.1
  simp only [LinearEquiv.coe_coe] at hφ hH hθ
  refine ⟨W, Wu, A, L.toLinearMap, hpins, ?_, ?_, ?_⟩
  · let L' : (Fin W.g → ℂ) ≃ₗ[ℝ] Vsp A.T.dim := (conjL W.g).trans (L.restrictScalars ℝ)
    have hL' : ∀ z, L' z = L (star z) := fun z => rfl
    refine l2_norm_fundamental_domain A.T A.s A.s_mem L' W.Pm.range ?_ Wu.Fd Wu.c8 Wu.θ ?_ Wu.Hm ?_ Wu.c9
    · intro γ
      rw [A.lat γ]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(W.φ k).symm ⟨v, hv⟩, ?_⟩
        have e1 : A.φ v = L' (W.Pm ((W.φ k).symm ⟨v, hv⟩)) := by
          rw [hL', ← hφ]; simp
        rw [e1, LinearEquiv.symm_apply_apply]
      · rintro ⟨a, ha⟩
        refine ⟨_, (W.φ k a).2, ?_⟩
        rw [hφ a, ← hL', ha, LinearEquiv.apply_symm_apply]
    · intro z
      rw [hL', hθ, star_star, norm_star]
    · intro z
      rw [hL']
      have h1 := ChA.re_Hf (L (star z)) (L (star z))
      rw [hH, star_star, real_inner_self_eq_norm_sq] at h1
      rw [← h1]
      simp
  · intro i
    have h1 := hHm D T h j hj σ hσ k xf hort W Wu i
    have h2 := ChA.re_Hf (L (Pi.single i 1)) (L (Pi.single i 1))
    have hs : star (Pi.single i (1 : ℂ) : Fin W.g → ℂ) = Pi.single i 1 := by
      ext j'
      by_cases hij : j' = i <;> simp [hij]
    rw [hH, hs, real_inner_self_eq_norm_sq] at h2
    have h3 : ‖L (Pi.single i 1)‖ ^ 2 ≤ 1 := by rw [← h2]; simpa using h1
    show ‖L (Pi.single i 1)‖ ≤ 1
    nlinarith [norm_nonneg (L (Pi.single i 1))]
  · rw [card_idx]
    have h2c := Formalism.L2.Pj.DatLin.two_card ((T.U j σ).X k).cmType
    rw [finrank_eq D] at h2c
    have : ((T.U j σ).X k).Ψ.card = D.R.f := by omega
    rw [this]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
