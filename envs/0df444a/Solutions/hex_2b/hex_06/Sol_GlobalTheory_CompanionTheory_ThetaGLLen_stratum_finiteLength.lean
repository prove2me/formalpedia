-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.stratum_finiteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:30.2898+00:00
-- url     : https://prove2.me/submissions/347c3143-da00-4d53-8421-257680b171c3

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
import Theorems.hex_54.hex_e6.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_coinv_of_subsingleton
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_coinv_of_equiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1a.hex_43.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_fibRep_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_68.hex_a9.Thm_GlobalTheory_T_coinvariants_finite_of_smooth_levi
import Theorems.hex_ac.hex_a8.Thm_GlobalTheory_T_fibre_representation_smooth
import Theorems.hex_09.hex_b2.Thm_GlobalTheory_T_finite_twisted_rank_quotient
import Theorems.hex_c5.hex_32.Thm_GlobalTheory_T_omega_equiv_induced_fibre
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
namespace GlobalTheory.CompanionTheory.ThetaGLLen
theorem _root_.solution (hI : InductionFiniteLength k) {μ : kˣ →* ℂˣ} (hμ : IsSmoothChar μ) (κ : ℕ)
    (ψ : GL a k →* ℂˣ) : HasFiniteLength (coinv (omegaOn a b μ {κ}) ψ) := by
  by_cases hκ : κ ≤ Fintype.card b
  · let e : Fin κ ⊕ Fin (Fintype.card b - κ) ≃ b :=
      (stdSum (Nat.add_sub_cancel' hκ)).trans (Fintype.equivFin b).symm
    obtain ⟨E⟩ := GlobalTheory.T.omega_equiv_induced_fibre k a b (Fin κ) (Fin (Fintype.card b - κ)) e κ (Fintype.card_fin κ).symm μ hμ
    refine coinv_of_equiv E ψ (GlobalTheory.T.coinvariants_finite_of_smooth_levi k hI _ _ b _ _ e _ (GlobalTheory.T.fibre_representation_smooth k a _ _ μ hμ κ) ψ ?_)
    let τ := fibRep (k := k) a (Fin κ) (Fin (Fintype.card b - κ)) μ κ
    let ω : GL a k →* ℂˣ := (fibChar a (Fin κ) (Fin (Fintype.card b - κ)) μ).comp (MonoidHom.inl _ _)
    have hfin := GlobalTheory.T.finite_twisted_rank_quotient k a (Fin κ) κ (Fintype.card_fin κ).symm (ψ * ω⁻¹)
    have hle : twRel (rightRep (k := k) a (Fin κ) κ) (ψ * ω⁻¹) ≤ twRel (τ.comp (MonoidHom.inl _ _)) ψ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, φ, rfl⟩
      have h1 : ∀ φ' : SB (RankIn k a (Fin κ) {κ}), τ (g, 1) φ' = (ω g : ℂ) • rightRep (k := k) a (Fin κ) κ g φ' := by
        intro φ'
        refine Subtype.ext (funext fun y => ?_)
        show (fibRep a (Fin κ) (Fin (Fintype.card b - κ)) μ κ (g, 1, 1) φ').1 y = _
        rw [fibRep_apply]
        rfl
      have h2 : rightRep (k := k) a (Fin κ) κ g φ - (((ψ * ω⁻¹) g : ℂˣ) : ℂ) • φ =
          ((ω g)⁻¹ : ℂˣ).1 • (τ (g, 1) φ - (ψ g : ℂ) • φ) := by
        rw [h1, smul_sub, smul_smul, smul_smul]
        simp [mul_comm]
      rw [SetLike.mem_coe, h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, φ, rfl⟩)
    exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  · have : IsEmpty (RankIn k a b {κ}) := ⟨fun x => hκ (by
      have h := rank_le_card_height x.1
      rw [show x.1.rank = κ from x.2] at h
      exact h)⟩
    have : Subsingleton (SB (RankIn k a b {κ})) :=
      ⟨fun f g => Subtype.ext (funext fun x => isEmptyElim x)⟩
    exact coinv_of_subsingleton _ _
end GlobalTheory.CompanionTheory.ThetaGLLen
