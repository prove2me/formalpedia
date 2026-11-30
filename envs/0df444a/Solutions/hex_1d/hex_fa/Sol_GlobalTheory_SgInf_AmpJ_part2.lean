-- Prove2me | solution 1 for GlobalTheory.SgInf.AmpJ.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:59.365328+00:00
-- url     : https://prove2.me/submissions/d12ac76f-4cea-4b16-9e25-505b6f10b5e6

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
import Theorems.hex_76.hex_20.Thm_GlobalTheory_SgInf_AmpJ_integral_map_of_ae_leftInv
import Theorems.hex_60.hex_47.Thm_GlobalTheory_SgInf_AmpJ_unit_of_mem
import Theorems.hex_e4.hex_69.Thm_GlobalTheory_SgInf_AmpJ_pt
import Theorems.hex_76.hex_d0.Thm_GlobalTheory_SgInf_AmpJ_measurable_mulP
import Theorems.hex_54.hex_63.Thm_GlobalTheory_SgInf_AmpJ_measurable_splitS
import Theorems.hex_d7.hex_60.Thm_GlobalTheory_SgInf_AmpJ_splitS_mul
import Theorems.hex_1e.hex_4c.Thm_GlobalTheory_SgInf_AmpJ_measurable_ambientMatrixFourFoldInverse
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_56.hex_06.Thm_GlobalTheory_HaarInversion_measurable_invM
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_9e.hex_41.Thm_GlobalTheory_SgInf_invM_invM
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_SgInf_measurable_invM
import Theorems.hex_c2.hex_db.Thm_GlobalTheory_T_unimodular_besselSubgroups_UW_N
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
namespace GlobalTheory.SgInf.AmpJ
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp]
    {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [CompleteSpace Wq]
    (σ : Mat k r → (H →L[ℂ] H)) (z z' : Fin (2 * r + k + 1) → ℂ) (c₀ : ℂ) (π : Mat k r → (Wp →L[ℂ] Wp))
    (π' : Mat k r → (Wq →L[ℂ] Wq)) (μW μW' μN : Measure (Mt k r)) (x y : H) (ξ : Wp) (ξ' : Wq)
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    (hπ : IsURepOn (UWset k r z) π) (hπ' : IsURepOn (UWset k r z') π')
    (hμW : IsHaarOn (UWset k r z) μW) (hμW' : IsHaarOn (UWset k r z') μW') (hμN : IsHaarOn (Nset k r) μN)
    (γ : Mat k r) :
    besselJ k r z z' c₀ π π' μW μN μW' (fun g => coef σ x y g • rk1 ξ ξ') γ =
      Iint (psi k r z c₀) (psi k r z' c₀) π π'
        ((μW.prod μN).map fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2)
        ((μW'.prod μN).map fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2) σ x y ξ ξ' γ := by
  have := hμW.1; have := hμW'.1; have := hμN.1
  have : BorelSpace (Mt k r × Mt k r) := Prod.borelSpace
  have : BorelSpace ((Mt k r × Mt k r) × (Mt k r × Mt k r)) := Prod.borelSpace
  have : MeasurableEq ((Mt k r × Mt k r) × (Mt k r × Mt k r)) := ⟨isClosed_diagonal.measurableSet⟩
  have aeOf : ∀ {S : Set (Mat k r)} {μ : Measure (Mt k r)}, IsHaarOn S μ → ∀ᵐ x ∂μ, Matrix.of x ∈ S := by
    intro S μ hμ
    rw [ae_iff]
    simpa using hμ.2.2.1
  have hae : ∀ᵐ p ∂((μW.prod μN).prod (μW'.prod μN)),
      Matrix.of p.1.1 ∈ UWset k r z ∧ Matrix.of p.1.2 ∈ Nset k r ∧
        Matrix.of p.2.1 ∈ UWset k r z' ∧ Matrix.of p.2.2 ∈ Nset k r := by
    have a1 := (Measure.quasiMeasurePreserving_fst (μ := μW.prod μN) (ν := μW'.prod μN)).ae ((Measure.quasiMeasurePreserving_fst (μ := μW) (ν := μN)).ae (aeOf hμW))
    have a2 := (Measure.quasiMeasurePreserving_fst (μ := μW.prod μN) (ν := μW'.prod μN)).ae ((Measure.quasiMeasurePreserving_snd (μ := μW) (ν := μN)).ae (aeOf hμN))
    have a3 := (Measure.quasiMeasurePreserving_snd (μ := μW.prod μN) (ν := μW'.prod μN)).ae ((Measure.quasiMeasurePreserving_fst (μ := μW') (ν := μN)).ae (aeOf hμW'))
    have a4 := (Measure.quasiMeasurePreserving_snd (μ := μW.prod μN) (ν := μW'.prod μN)).ae ((Measure.quasiMeasurePreserving_snd (μ := μW') (ν := μN)).ae (aeOf hμN))
    filter_upwards [a1, a2, a3, a4] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

  have hWi : μW.map invM = μW := ((GlobalTheory.T.unimodular_besselSubgroups_UW_N k r z hz hT μW).2.2 hμW).1.2
  have hW'i : μW'.map invM = μW' := ((GlobalTheory.T.unimodular_besselSubgroups_UW_N k r z' hz' hT' μW').2.2 hμW').1.2
  have hNi : μN.map invM = μN := ((GlobalTheory.T.unimodular_besselSubgroups_UW_N k r z hz hT μN).2.1 hμN).1.2
  have hinv4 : ((μW.prod μN).prod (μW'.prod μN)).map inv4 = (μW.prod μN).prod (μW'.prod μN) := by
    unfold inv4
    rw [← Measure.map_prod_map _ _ (measurable_invM.prodMap measurable_invM)
      (measurable_invM.prodMap measurable_invM), ← Measure.map_prod_map _ _ measurable_invM measurable_invM,
      ← Measure.map_prod_map _ _ measurable_invM measurable_invM, hWi, hW'i, hNi]
  have hii : ∀ᵐ p ∂((μW.prod μN).prod (μW'.prod μN)), inv4 (inv4 p) = p := by
    filter_upwards [hae] with p hp
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := hp
    show ((invM (invM a), invM (invM b)), (invM (invM c), invM (invM d))) = ((a, b), (c, d))
    rw [invM_invM _ (unit_of_mem h1.1), invM_invM _ (unit_of_mem h2.1), invM_invM _ (unit_of_mem h3.1),
      invM_invM _ (unit_of_mem h4.1)]
  have hsplit : ∀ᵐ p ∂((μW.prod μN).prod (μW'.prod μN)),
      Prod.map splitS splitS (Prod.map mulP mulP p) = p := by
    filter_upwards [hae] with p hp
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := hp
    show (splitS (lmulM (Matrix.of a) b), splitS (lmulM (Matrix.of c) d)) = ((a, b), (c, d))
    rw [splitS_mul hz hT hπ (a, b) h1 h2, splitS_mul hz' hT' hπ' (c, d) h3 h4]
  unfold besselJ Iint
  rw [show (fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2) = mulP from rfl,
    Measure.map_prod_map _ _ measurable_mulP measurable_mulP,
    integral_map_of_ae_leftInv (measurable_mulP.prodMap measurable_mulP)
      (measurable_splitS.prodMap measurable_splitS) hsplit]
  conv_lhs => rw [← hinv4]
  rw [integral_map_of_ae_leftInv measurable_ambientMatrixFourFoldInverse measurable_ambientMatrixFourFoldInverse hii]
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact (pt σ z z' c₀ π π' x y ξ ξ' hz hT hz' hT' hπ hπ' γ h1 h2 h3 h4).symm
end GlobalTheory.SgInf.AmpJ
