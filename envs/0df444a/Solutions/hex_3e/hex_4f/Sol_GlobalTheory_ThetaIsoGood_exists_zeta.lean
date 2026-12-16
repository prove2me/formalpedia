-- Prove2me | solution 1 for GlobalTheory.ThetaIsoGood.exists_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:58:09.083612+00:00
-- url     : https://prove2.me/submissions/a805a312-d9e6-4cb4-b92e-d75fc44e115a

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_37.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleFirstFactorStatement
import Definitions.hex_1d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunctionStatement
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeft
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_e8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersParabolicInduction
import Theorems.hex_db.hex_74.Thm_P2M_GlobalTheory_ThetaIsoGood_mapA_add__9be5a6f8d13e
import Theorems.hex_14.hex_c4.Thm_P2M_GlobalTheory_ThetaIsoGood_mapA_smul__6ee95b24faee
import Theorems.hex_56.hex_74.Thm_GlobalTheory_ThetaIsoGood_mapA_left
import Theorems.hex_79.hex_8e.Thm_GlobalTheory_ThetaIsoGood_mapA_ne
import Theorems.hex_86.hex_20.Thm_GlobalTheory_ThetaIsoGood_indVal_injective
import Theorems.hex_fc.hex_58.Thm_GlobalTheory_ThetaIsoGood_range_indVal
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_ThetaIsoGood_indVal_pairInd
import Theorems.hex_c2.hex_75.Thm_GlobalTheory_ThetaIsoGood_exists_lift
import Theorems.hex_e7.hex_70.Thm_GlobalTheory_ThetaIsoGood_map_eq_top_of_irr
import Theorems.hex_38.hex_02.Thm_Formalism_FourierDecayAlt_P_A5x2_exists_lift
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_d0.hex_50.Thm_GlobalTheory_DblSiegelScal_exists_lift
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_d4.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassFunctionSumIntegral_exists_lift
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_55.hex_8b.Thm_GlobalTheory_KSplitInd_mapA_mem_indSp
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_KSplit_indSp_irreducible
import Theorems.hex_1d.hex_d0.Thm_GlobalTheory_KSplit_indicator_intM_mem_SB
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_KSplit_mapA_omA_right
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_35.hex_34.Thm_GlobalTheory_SmallThetaModules_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_c8.hex_a5.Thm_GlobalTheory_SplitFlip_omA_mem_SB
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_T_unramified_character_normalized_equivariant_functional
import Theorems.hex_1d.hex_41.Thm_GlobalTheory_TameResidue_exists_lift
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open GlobalTheory GlobalTheory.ThetaIsoGood
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThetaIsoGood
theorem _root_.solution (H : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ)
    (h0 : IsSmU (χ 0)) (h1 : IsSmU (χ 1)) (hν : IsSmU (χ 0 / χ 1)) (hu : IsUnram (χ 0 / χ 1)) :
    ∃ P : (Matrix (Fin (b 0)) (Fin (b 0 + b 1)) k → ℂ) →ₗ[ℂ] IndSp (pairPlace b rfl) (ofChar (pairChar k b χ)),
      (∀ y, ∃ Φ ∈ SB _, P Φ = y) ∧ (∃ Φ ∈ SB _, P Φ ≠ 0) ∧
      (∀ g, ∀ Φ ∈ SB _, P (omA (χ 0 / χ 1) (χ 1) g 1 Φ) = P Φ) ∧
      ∀ h, ∀ Φ ∈ SB _, P (omA (χ 0 / χ 1) (χ 1) 1 h Φ) = pairInd k b rfl χ h (P Φ) := by
  obtain ⟨l, hl, hl1⟩ := GlobalTheory.T.unramified_character_normalized_equivariant_functional k (b 0) _ (((b 0 + b 1 : ℕ) : ℂ) / 2) hν hu
  obtain ⟨P, hp⟩ := exists_lift (SB (Matrix (Fin (b 0)) (Fin (b 0 + b 1)) k)) (indVal b χ) (indVal_injective b χ)
    (mapA (b 1) l (χ 0 / χ 1) (χ 1)) (fun Φ hΦ => by
      rw [range_indVal]
      exact GlobalTheory.KSplitInd.mapA_mem_indSp k _ _ _ _ l h1 hl Φ hΦ)
    (fun x hx y hy => mapA_add' hl hx hy) (fun c x hx => mapA_smul' hl c hx)
  have tr0 : ∀ h, ∀ Φ ∈ SB _, indVal b χ (P (omA (χ 0 / χ 1) (χ 1) 1 h Φ)) = fun y => indVal b χ (P Φ) (y * h) :=
    fun h Φ hΦ => by
    funext y
    rw [hp _ (omA_mem_SB _ _ _ _ hΦ), mapA_omA_right, hp _ hΦ]
  have ne : ∃ Φ ∈ SB _, P Φ ≠ 0 := by
    obtain ⟨Φ, hΦ, h0⟩ := mapA_ne (a' := b 1) (ν := χ 0 / χ 1) (β := χ 1) (l := l)
      ⟨_, indicator_intM_mem_SB, by rw [hl1]; exact one_ne_zero⟩
    exact ⟨Φ, hΦ, fun h => h0 (by rw [← hp Φ hΦ, h, map_zero, Pi.zero_apply])⟩
  have on := map_eq_top_of_irr _ _ (indVal_injective b χ) _ (range_indVal b χ)
    (indSp_irreducible H k (b 0) (b 1) _ _ h0 h1) P
    (fun Φ hΦ x => ⟨_, omA_mem_SB (χ 0 / χ 1) (χ 1) 1 x hΦ, tr0 x Φ hΦ⟩) ne
  refine ⟨P, fun y => ?_, ne, fun g Φ hΦ => indVal_injective b χ ?_,
    fun h Φ hΦ => indVal_injective b χ ((tr0 h Φ hΦ).trans (indVal_pairInd b χ h _).symm)⟩
  · exact Submodule.mem_map.1 (on.ge Submodule.mem_top)
  · rw [hp _ (omA_mem_SB _ _ _ _ hΦ), hp _ hΦ, mapA_left hl g hΦ]
end GlobalTheory.ThetaIsoGood
