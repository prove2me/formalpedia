-- Prove2me | solution 1 for GlobalTheory.CompactDualQuot.quotFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:12:29.007288+00:00
-- url     : https://prove2.me/submissions/1420cebc-faa9-453e-b07f-a2ba9a0c43e5

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGaugeStatement
import Definitions.hex_e7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasureStatement
import Definitions.hex_95.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinatesStatement
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentGStatement
import Definitions.hex_8d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVectorStatement
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadricStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompareStatement
import Definitions.hex_60.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliserStatement
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_24.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizerStatement
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsOrthogonalComplementIsometryEmbeddingTraStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlockStatement
import Definitions.hex_77.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProofStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCompactMatrixEntryAbsSumSublevel
import Theorems.hex_b3.hex_f7.Thm_GlobalTheory_CompactDualQuot_formula_base
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_64.Thm_GlobalTheory_CompactDualQuot_qf_baseVec
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompactDualQuot_sg_ne_zero
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_33.hex_bc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PerpendicularEmbedding_cM_pos
import Theorems.hex_f1.hex_50.Thm_GlobalTheory_PerpFrameTranslate_act_mul
import Theorems.hex_22.hex_59.Thm_GlobalTheory_PerpFrameTranslate_act_one
import Theorems.hex_66.hex_f0.Thm_GlobalTheory_QuadricSection_exists_isSection
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_RealPlaceCompare_act_mul
import Theorems.hex_27.hex_f6.Thm_GlobalTheory_RealPlaceCompare_act_one
import Theorems.hex_40.hex_09.Thm_GlobalTheory_RealPlaceCompare_exists_isDxDq
import Theorems.hex_2c.hex_c8.Thm_GlobalTheory_T_exists_isOrthogonalComplementIsometryEmbedding_translate
import Theorems.hex_e0.hex_28.Thm_GlobalTheory_T_exists_unitaryBlockEmbedding_onto_stabiliser
import Theorems.hex_27.hex_e2.Thm_GlobalTheory_T_orthogonalComplement_unitary_embedding_conj_block
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_UpqUnimodular_isMulRightInvariant_of_isHaarMeasure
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
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some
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
open GlobalTheory GlobalTheory.CompactDualQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.CompactDualQuot
theorem _root_.solution (c : CDHaar) (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q))
    (he : SignCompat e) : QuotFormula c P Q P' Q' (sg (e none)) := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  obtain ⟨j₀, hj₀, hjc₀, hjr₀⟩ := GlobalTheory.T.exists_unitaryBlockEmbedding_onto_stabiliser _ _ _ _ e he
  intro x₀ hx₀
  constructor
  · obtain ⟨s₀, hs₀⟩ := GlobalTheory.QuadricSection.exists_isSection _ _ _ _ (sg_ne_zero (e none))
      (qf_baseVec e)
    obtain ⟨A, hA⟩ := GlobalTheory.T.exists_isOrthogonalComplementIsometryEmbedding_translate _ _ _ _ e he j₀ hj₀ (s₀ x₀)
    rw [hs₀.2 x₀ hx₀] at hA
    exact ⟨(A, _), hA⟩
  rintro ⟨A, j⟩ hA
  obtain ⟨g₀, hg₀, hj⟩ := GlobalTheory.T.orthogonalComplement_unitary_embedding_conj_block _ _ _ _ e he j₀ hj₀ x₀ A j hx₀ hA
  have hinv : act g₀⁻¹ x₀ = baseVec e := by
    rw [← hg₀, ← GlobalTheory.RealPlaceCompare.act_mul, inv_mul_cancel, GlobalTheory.RealPlaceCompare.act_one]
  refine ⟨?_, GlobalTheory.RealPlaceCompare.exists_isDxDq P Q, fun fib hf =>
    ⟨GlobalTheory.QuadricSection.exists_isSection _ _ _ _ (sg_ne_zero _) hx₀, fun s hs f hfm => ?_⟩⟩
  · ext g
    refine ⟨?_, fun hg => ?_⟩
    · rintro ⟨k, rfl⟩; exact (hA.2.2 k).1
    · obtain ⟨k, hk⟩ : g₀⁻¹ * g * g₀ ∈ Set.range j₀ := by
        rw [hjr₀]
        change act _ _ = _
        rw [GlobalTheory.RealPlaceCompare.act_mul, GlobalTheory.RealPlaceCompare.act_mul, hg₀, hg, hinv]
      exact ⟨k, by change j k = g; rw [hj, hk]; group⟩
  · haveI := c.haar P Q
    haveI := GlobalTheory.UpqUnimodular.isMulRightInvariant_of_isHaarMeasure P Q _ (c.haar P Q)
    have H := formula_base c e he hf j₀ hj₀ hjc₀ hjr₀ (s := fun y => s y * g₀)
      ⟨hs.1.mul_const g₀, fun y hy => by rw [GlobalTheory.RealPlaceCompare.act_mul, hg₀, hs.2 y hy]⟩
      (f := fun g => f (g * g₀⁻¹)) (hfm.comp (measurable_mul_const _))
    rw [lintegral_mul_right_eq_self] at H
    simp only [hj, ← mul_assoc]
    rw [H, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using cM_pos _) ENNReal.ofReal_ne_top,
      one_mul]
end GlobalTheory.CompactDualQuot
