-- Prove2me | solution 1 for GlobalTheory.VolRatioUnfold.arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:46:31.2438+00:00
-- url     : https://prove2.me/submissions/f909e73d-e196-444f-a323-fda8654104dc

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_66.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopFacts
import Definitions.hex_0a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSchwartzBruhatIndicatorLocalLatticeCompletionStatement
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLattStatement
import Definitions.hex_67.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndicatorCompletedLatticeEqFinprodLocalStatement
import Definitions.hex_90.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualLatticeCompletionMaxOrderStatement
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalComponentAdelicAddCharStatement
import Definitions.hex_65.hex_21.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdicIntegersCharacterDualIndexEqResidueCardZpowStatement
import Definitions.hex_f4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRealAdeleCoordinatesCmTypeStatement
import Definitions.hex_e4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRealAdelicHermitianSignatureCoordinatesStatement
import Definitions.hex_81.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualSumPairingMapEqPiStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreMeasureFamilyMapHomeomorphStatement
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibreIntegralPiProdEqProdFibreIntegralStatement
import Definitions.hex_1a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOrthogonalComplementUnitaryFrameOfMatrixStatement
import Definitions.hex_11.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitarySignatureStabiliserCosetCutoffStatement
import Definitions.hex_c7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryQuotientIntegralProdOverPlacesStatement
import Definitions.hex_dc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreLintegralNeZeroOfPosStatement
import Definitions.hex_70.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatioOfUnfolding
import Theorems.hex_e9.hex_98.Thm_GlobalTheory_VolRatioUnfold_hR_ratTup
import Theorems.hex_52.hex_74.Thm_GlobalTheory_VolRatioUnfold_exists_bump
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_02.hex_5a.Thm_GlobalTheory_ArchUnitaryTop_top_facts
import Theorems.hex_97.hex_71.Thm_GlobalTheory_FockCompare_SymplVal_trace_tensor
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_96.hex_77.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ActionCoordinates_herm_self
import Theorems.hex_0f.hex_96.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PerpendicularEmbedding_herm_self
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_73.hex_71.Thm_GlobalTheory_Mem_VolExists_infEmb_sigR
import Theorems.hex_23.hex_33.Thm_GlobalTheory_Mem_VolInfIso_infEmb_sigR
import Theorems.hex_47.hex_4a.Thm_GlobalTheory_QuadricSection_form_self
import Theorems.hex_4b.hex_82.Thm_GlobalTheory_RealPlaceCompare_bil_eq
import Theorems.hex_b3.hex_f9.Thm_GlobalTheory_RealPlaceCompare_continuous_qf
import Theorems.hex_40.hex_09.Thm_GlobalTheory_RealPlaceCompare_exists_isDxDq
import Theorems.hex_87.hex_64.Thm_GlobalTheory_RealPlaceCompare_herm_eq
import Theorems.hex_fd.hex_a5.Thm_GlobalTheory_RealPlaceCompare_isAddHaar_dx
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_RealPlaceCompare_isDxDq_local
import Theorems.hex_95.hex_47.Thm_GlobalTheory_RealPlaceCompare_qf_eq
import Theorems.hex_1b.hex_27.Thm_GlobalTheory_RealPlaceCompare_qf_zero
import Theorems.hex_39.hex_67.Thm_GlobalTheory_SelfDualLatticeCompare_trace_tensor
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_StabiliserCutoff_qf_eq
import Theorems.hex_e8.hex_9f.Thm_GlobalTheory_T_exists_realAdele_coordinates_cmType
import Theorems.hex_94.hex_5d.Thm_GlobalTheory_T_exists_realAdelicHermitian_signature_coordinates
import Theorems.hex_c2.hex_bb.Thm_GlobalTheory_T_exists_unitarySignatureStabiliserCosetCutoff
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_T_fibreIntegral_pi_prod_eq_prod_fibreIntegral
import Theorems.hex_76.hex_19.Thm_GlobalTheory_T_hermitianNormFibre_lintegral_ne_zero_of_pos
import Theorems.hex_eb.hex_5c.Thm_GlobalTheory_T_isFibreMeasureFamily_map_homeomorph
import Theorems.hex_0f.hex_7e.Thm_GlobalTheory_T_isOrthogonalComplementUnitaryFrame_of_matrix
import Theorems.hex_9b.hex_b3.Thm_GlobalTheory_T_selfDual_sumPairing_map_eq_pi
import Theorems.hex_3f.hex_da.Thm_GlobalTheory_T_unitaryQuotientIntegral_prod_over_places
import Theorems.hex_72.hex_26.Thm_GlobalTheory_UnfoldingCompare_eq_of_frame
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.VolRatioUnfold
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.VolRatioUnfold
theorem _root_.solution (hR3 : ActionCoordinates.RealPlaceMeasures) (c : CDHaar) (hσ : IsCMExt F E σ) {T : Type} [Fintype T]
    {τ : T → (E →+* ℂ)} {θ : T → (Ainf F ⊗[F] E →+* ℂ)}
    (hτ : Function.Bijective fun ρ => InfinitePlace.mk (τ ρ)) (hθ : ∀ ρ, IsInfEmb (τ ρ) (θ ρ))
    {M P Q P' Q' : ℕ} (hM : P + Q = M) (hM' : P' + Q' + 1 = P + Q) {J : Matrix (Fin M) (Fin M) E}
    (hJ : IsHermND σ J) {A : T → Matrix (Fin P ⊕ Fin Q) (Fin M) ℂ}
    (hA : ∀ ρ, (A ρ)ᴴ * Formalism.UG.Jpq P Q * A ρ = J.map (τ ρ)) (x : Fin M → E) (β : F) (hβ : β = 1 ∨ β = -1)
    (hx : hE σ J x x = algebraMap F E β) (ψ : AddChar (AF F) ℂ) (hψ : ∀ a, psiInf F ψ a = LocalAdditiveCharacterDual.stdInf F a) :
    ∃ (Φi : (Fin 1 → Fin M → Ainf F ⊗[F] E) → ℝ≥0∞) (a : ℝ≥0∞), Measurable Φi ∧ a ≠ 0 ∧ a ≠ ⊤ ∧
      (∀ (μi : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (νi : Measure (Ainf F))
          (fi : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)),
        SelfDual μi (fun X Y => psiInf F ψ (BR (Ainf F) σ J X Y)) →
        SelfDual νi (fun s t => psiInf F ψ (s * t)) →
        IsFibreFamily μi (fun X => qR (Ainf F) σ J (X 0)) id Set.univ νi {c | ∀ w, c w ≠ 0} fi →
        ∫⁻ X, Φi X ∂(fi (algebraMap F (Ainf F) β)) = a) ∧
      ∀ (C : T → Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ)
        (j : (T → UpqT P' Q') →* (T → UpqT P Q)) (o : (T → UpqT P Q) → (Fin 1 → Fin M → Ainf F ⊗[F] E))
        (ν : Measure (LatticeTensorUnfolding.RCosets j)),
        (∀ ρ, (C ρ)ᴴ * Formalism.UG.Jpq P Q * C ρ = Formalism.UG.Jpq P' Q' ∧
          ((C ρ)ᴴ * Formalism.UG.Jpq P Q) *ᵥ (A ρ *ᵥ fun i => τ ρ (x i)) = 0) →
        (∀ b ρ, UpqT.mat (j b ρ) * C ρ = C ρ * UpqT.mat (b ρ) ∧
          UpqT.mat (j b ρ) *ᵥ (A ρ *ᵥ fun i => τ ρ (x i)) = A ρ *ᵥ fun i => τ ρ (x i)) →
        (∀ g ρ, (A ρ *ᵥ fun i => θ ρ (o g 0 i)) = UpqT.mat (g ρ)⁻¹ *ᵥ (A ρ *ᵥ fun i => τ ρ (x i))) →
        LatticeTensorUnfolding.IsQuotMeasure j (Measure.pi fun _ => c.cd P Q) (Measure.pi fun _ => c.cd P' Q') ν →
        ∫⁻ s : LatticeTensorUnfolding.RCosets j, Φi (o s.out) ∂ν = (ActionCoordinates.cM M)⁻¹ ^ Fintype.card T * a := by
  classical
  obtain ⟨hSD, -, hQ⟩ := hR3
  obtain ⟨r, hr1, hr2, hrθ, hrs, hrn⟩ := GlobalTheory.T.exists_realAdele_coordinates_cmType F E σ hσ T τ θ hτ hθ
  obtain ⟨e, he, heh⟩ := GlobalTheory.T.exists_realAdelicHermitian_signature_coordinates F E σ hσ T τ θ hτ hθ M P Q hM J hJ A hA
  haveI : BorelSpace (Fin 1 → Fin M → Ainf F ⊗[F] E) := (GlobalTheory.ArchUnitaryTop.top_facts F E σ M 1 J).2.1
  haveI : BorelSpace (Ainf F) := ⟨rfl⟩
  obtain ⟨fib, hfib⟩ := GlobalTheory.RealPlaceCompare.exists_isDxDq P Q

  obtain ⟨b, hb1, hb⟩ : ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ r (algebraMap F (Ainf F) β) = fun _ => b := by
    rcases hβ with rfl | rfl
    · exact ⟨1, Or.inl rfl, by rw [map_one, map_one]; rfl⟩
    · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one, map_neg, map_one]; rfl⟩
  have hb0 : b ≠ 0 := by rcases hb1 with rfl | rfl <;> norm_num
  have htr : ∀ z ρ, r (Algebra.trace (Ainf F) (Ainf F ⊗[F] E) z) ρ = 2 * (θ ρ z).re := by
    intro z ρ
    have h := hrθ (Algebra.trace (Ainf F) (Ainf F ⊗[F] E) z) ρ
    have h0 : Algebra.trace (Ainf F) (Ainf F ⊗[F] E) z ⊗ₜ[F] (1 : E) = z + sigR (Ainf F) σ z :=
      GlobalTheory.SelfDualLatticeCompare.trace_tensor (Ainf F) hσ z
    rw [h0, map_add, GlobalTheory.Mem.VolExists.infEmb_sigR hσ (hθ ρ), Complex.add_conj] at h
    exact_mod_cast h
  have hhalf : ∀ ρ, r (algebraMap F (Ainf F) (1 / 2)) ρ = 1 / 2 := by
    intro ρ
    have h2 : algebraMap F (Ainf F) (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap F (Ainf F)) 2, ← map_mul]; norm_num
    have h3 := congrFun (congrArg r h2) ρ
    rw [map_mul, map_one, map_ofNat] at h3
    simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.one_apply] at h3
    linarith
  have hq : ∀ X ρ, ActionCoordinates.qf (e X ρ) = r (qR (Ainf F) σ J (X 0)) ρ := by
    intro X ρ
    rw [qR, map_mul, Pi.mul_apply, hhalf, htr, heh, ActionCoordinates.qf]; ring
  set xr : T → ActionCoordinates.Wsp P Q := fun ρ => A ρ *ᵥ fun i => τ ρ (x i) with hxr
  have hxe : ∀ ρ, e (ratTup (Ainf F) fun _ => x) ρ = xr ρ := by
    intro ρ
    rw [he]
    congr 1
    funext i
    exact (hθ ρ).1 (x i)
  have hxq : ∀ ρ, ActionCoordinates.qf (xr ρ) = b := by
    intro ρ
    have h1 := heh (ratTup (Ainf F) fun _ => x) (ratTup (Ainf F) fun _ => x) ρ
    rw [hxe, ActionCoordinates.herm_self] at h1
    have h2 : hR (Ainf F) σ J (ratTup (F := F) (Ainf F) (fun _ : Fin 1 => x) 0) (ratTup (F := F) (Ainf F) (fun _ : Fin 1 => x) 0) =
        algebraMap F (Ainf F) β ⊗ₜ[F] (1 : E) := by
      refine (hR_ratTup (Ainf F) J x x).trans ?_
      rw [hx, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rfl
    rw [h2, ← hrθ, hb] at h1
    exact_mod_cast h1.symm
  have hx0 : ∀ ρ, xr ρ ≠ 0 := by
    intro ρ h
    have := hxq ρ
    rw [h, GlobalTheory.RealPlaceCompare.qf_eq, GlobalTheory.RealPlaceCompare.qf_zero] at this
    exact hb0 this.symm
  choose φ hφ hφx using fun ρ => exists_bump (hx0 ρ)
  have hφm : ∀ ρ, Measurable fun y => ENNReal.ofReal (φ ρ y) := fun ρ =>
    (hφ ρ).1.measurable.ennreal_ofReal
  have hΦm : Measurable fun z : T → ActionCoordinates.Wsp P Q => ∏ ρ, ENNReal.ofReal (φ ρ (z ρ)) :=
    Finset.measurable_prod _ fun ρ _ => (hφm ρ).comp (measurable_pi_apply ρ)
  have hem : Measurable e := e.continuous.measurable
  have hfb := GlobalTheory.RealPlaceCompare.isDxDq_local hfib b
  refine ⟨fun X => ∏ ρ, ENNReal.ofReal (φ ρ (e X ρ)), ∏ ρ, ∫⁻ y, ENNReal.ofReal (φ ρ y) ∂(fib b),
    hΦm.comp hem, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun ρ _ =>
      GlobalTheory.T.hermitianNormFibre_lintegral_ne_zero_of_pos hQ c P Q b hb1 (xr ρ) (hxq ρ) fib hfb (φ ρ) (hφ ρ).1 (hφx ρ)
  · refine ENNReal.prod_ne_top fun ρ _ => ?_
    have hi := (hfib.2.2 (φ ρ) (hφ ρ).1 (hφ ρ).2.1 (hφ ρ).2.2.1).1 b (Set.mem_univ _)
    exact hi.lintegral_lt_top.ne
  · intro μi νi fi hμ hν hfi
    have hdx : (ActionCoordinates.dx P Q).IsAddHaarMeasure := GlobalTheory.RealPlaceCompare.isAddHaar_dx P Q
    have h1 : μi.map e = Measure.pi fun _ : T => ActionCoordinates.dx P Q := by
      refine GlobalTheory.T.selfDual_sumPairing_map_eq_pi T _ _ e (-1) ActionCoordinates.bil _ hdx
        (((hSD (-1) (Or.inr rfl)).1 P Q _ hdx).2 rfl) μi _ (fun X Y => ?_) hμ
      rw [hψ, hrs]
      congr 4
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [BR, Fin.sum_univ_one, htr, heh, GlobalTheory.RealPlaceCompare.bil_eq, GlobalTheory.RealPlaceCompare.herm_eq,
        ← GlobalTheory.RealPlaceCompare.herm_star (e X ρ)]
      simp
    let r' : Ainf F ≃ₜ+ (T → ℝ) := { r.toAddEquiv with continuous_toFun := hr1, continuous_invFun := hr2 }
    have h2 : νi.map r' = volume := by
      refine GlobalTheory.T.selfDual_sumPairing_map_eq_pi T _ _ r' (-1) (fun t s : ℝ => t * s) volume inferInstance
        (((hSD (-1) (Or.inr rfl)).2 _ inferInstance).2 rfl) νi _ (fun s t => ?_) hν
      rw [hψ, hrs, map_mul]
      rfl
    have h3 := GlobalTheory.T.isFibreMeasureFamily_map_homeomorph _ _ _ _ e.toHomeomorph r'.toHomeomorph μi νi _
      (fun (z : T → ActionCoordinates.Wsp P Q) ρ => ActionCoordinates.qf (z ρ)) _ fi (fun X => funext fun ρ => hq X ρ) hfi
    have h1' : μi.map e.toHomeomorph = Measure.pi fun _ : T => ActionCoordinates.dx P Q := h1
    have h2' : νi.map r'.toHomeomorph = volume := h2
    rw [h1', h2'] at h3
    have hB : r'.toHomeomorph '' {c | ∀ w, c w ≠ 0} = {t | ∀ ρ, t ρ ≠ 0} := by
      ext t
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hrn a).1 ha
      · intro ht
        refine ⟨r.symm t, (hrn _).2 ?_, r.apply_symm_apply t⟩
        rw [r.apply_symm_apply]; exact ht
    rw [hB] at h3
    have hBo : IsOpen {t : T → ℝ | ∀ ρ, t ρ ≠ 0} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun ρ => isOpen_ne.preimage (continuous_apply ρ)
    have hfib' : IsFibreFamily (ActionCoordinates.dx P Q) ActionCoordinates.qf id {x | x ≠ 0} (volume : Measure ℝ) Set.univ fib := by
      rw [GlobalTheory.RealPlaceCompare.qf_eq]; exact hfib
    have h4 := GlobalTheory.T.fibreIntegral_pi_prod_eq_prod_fibreIntegral T _ (ActionCoordinates.dx P Q) ActionCoordinates.qf
      (by rw [GlobalTheory.RealPlaceCompare.qf_eq]; exact GlobalTheory.RealPlaceCompare.continuous_qf) _ isOpen_ne fib hfib' _ hBo _ h3
      (fun _ => b) (fun _ => hb0) φ hφ
    have h5 : r'.toHomeomorph.symm (fun _ => b) = algebraMap F (Ainf F) β := by
      rw [← hb]; exact r.symm_apply_apply _
    rw [h5] at h4
    exact (lintegral_map hΦm hem).symm.trans h4
  · intro C j o ν hC hj ho hν
    have hne : ∀ ρ, star (xr ρ) ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ xr ρ ≠ 0 := by
      intro ρ
      rw [GlobalTheory.QuadricSection.form_self, ← GlobalTheory.RealPlaceCompare.qf_eq, hxq]
      exact_mod_cast hb0
    let ι : T → UpqT P' Q' → UpqT P Q := fun ρ h => j (Pi.mulSingle ρ h) ρ
    have hι : ∀ ρ h, UpqT.mat (ι ρ h) * C ρ = C ρ * UpqT.mat h ∧ UpqT.mat (ι ρ h) *ᵥ xr ρ = xr ρ := by
      intro ρ h
      have := hj (Pi.mulSingle ρ h) ρ
      rwa [Pi.mulSingle_eq_same] at this
    have hjι : ∀ g ρ, j g ρ = ι ρ (g ρ) := fun g ρ =>
      GlobalTheory.UnfoldingCompare.eq_of_frame hM' (hne ρ) (hC ρ).1 (hC ρ).2
        ((hj g ρ).1.trans (hι ρ _).1.symm) ((hj g ρ).2.trans (hι ρ _).2.symm)
    have hfr : ∀ ρ, ActionCoordinates.IsPerpFrame (xr ρ) (Matrix.toLin' (C ρ)) (ι ρ) := fun ρ =>
      GlobalTheory.T.isOrthogonalComplementUnitaryFrame_of_matrix P Q P' Q' hM' (xr ρ) (by rw [hxq]; exact hb0) (C ρ) (hC ρ).1 (hC ρ).2 (ι ρ) (hι ρ)
    choose u hu using fun ρ => GlobalTheory.T.exists_unitarySignatureStabiliserCosetCutoff c P Q P' Q' (xr ρ) (by rw [hxq]; exact hb0) _ (ι ρ) (hfr ρ)
      ((hQ P Q b hb1 (xr ρ) (hxq ρ)).2.2 P' Q' _ _ (hfr ρ)).1
    have h := GlobalTheory.T.unitaryQuotientIntegral_prod_over_places hQ c T P Q P' Q' b hb1 xr hxq _ ι hfr u hu j hjι ν hν fib hfb _ hφm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hM] at h
    rw [← h]
    refine lintegral_congr fun s => Finset.prod_congr rfl fun ρ _ => ?_
    rw [he, ho]
    rfl
end GlobalTheory.VolRatioUnfold
