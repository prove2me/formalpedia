-- Prove2me | Definitions.hex_4f.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T09:52:42.856196+00:00
-- url     : https://prove2.me/theorems/4fdcbca4-9653-55e9-b002-7f83d5e8a07b
-- title:
--   PSConj Sat R
-- statement:
--   Definitions and structural lemmas for PSConj Sat R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Theorems.hex_e2.hex_49.Thm_Formalism_FG_CongrVAux_bwd
import Theorems.hex_70.hex_e7.Thm_Formalism_FG_CongrVAux_fwd
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_7e.hex_86.Thm_Formalism_L2_SG_Pf_LocTr_bwd
import Theorems.hex_85.hex_14.Thm_Formalism_L2_SG_Pf_LocTr_fwd
import Theorems.hex_e5.hex_04.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_MatLiftPf_left_inv
import Theorems.hex_90.hex_bd.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_MatLiftPf_right_inv
import Theorems.hex_be.hex_07.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_bwd
import Theorems.hex_6b.hex_44.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_fwd
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_21.hex_f8.Thm_Formalism_LT_CongrP_bwd
import Theorems.hex_b8.hex_9d.Thm_Formalism_LT_CongrP_fwd
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_24.hex_4d.Thm_P2M_Formalism_GM_leadingTermLemmas_map_smul__bc719bbdb6cf
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_f3.hex_b9.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
import Theorems.hex_b5.hex_82.Thm_P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
namespace UpperTheory.CBC.SatakeConjugationGLMap
section Local
variable {n : ℕ}
def glEquiv {L1 L2 : Type} [Field L1] [Field L2] (κ : L1 →+* L2) (hκ : Function.Bijective κ) :
    GL (Fin n) L1 ≃* GL (Fin n) L2 where
  toFun := Matrix.GeneralLinearGroup.map κ
  invFun := Matrix.GeneralLinearGroup.map (RingEquiv.ofBijective κ hκ).symm.toRingHom
  left_inv _ := Units.ext (Matrix.ext fun _ _ => (RingEquiv.ofBijective κ hκ).symm_apply_apply _)
  right_inv _ := Units.ext (Matrix.ext fun _ _ => (RingEquiv.ofBijective κ hκ).apply_symm_apply _)
  map_mul' := map_mul _
def InS {L : Type} [Field L] (O : Subring L) (ϖ : L) (j : ℕ) (g : GL (Fin n) L) : Prop :=
  ∃ a ∈ Formalism.UG.GLint (Fin n) O, ∃ b ∈ Formalism.UG.GLint (Fin n) O,
    (g : Matrix (Fin n) (Fin n) L) = (a : Matrix (Fin n) (Fin n) L) * Formalism.UG.diagJ n ϖ j * (b : Matrix (Fin n) (Fin n) L)
variable {E : Type} [Field E] [NumberField E]
end Local
section Conj
variable {M : Type} [Field M] [NumberField M]
end Conj
section Glob
variable {M : Type} [Field M] [NumberField M] [IsTotallyReal M] {n : ℕ}
def pre (s : Ad M ≃+* Ad M) (f : GA M n → ℂ) : GA M n → ℂ := fun g => f (Matrix.GeneralLinearGroup.map s.toRingHom g)
structure Rel (s : Ad M ≃+* Ad M) (P P' : UpperTheory.V.TR.CuspSub M n) : Prop where
  fwd : ∀ φ ∈ P.V, ∃ ψ ∈ P'.V, (ψ : GA M n → ℂ) = pre s φ
  bwd : ∀ ψ ∈ P'.V, ∃ φ ∈ P.V, (ψ : GA M n → ℂ) = pre s φ
theorem pre_memSm {s : Ad M ≃+* Ad M} {P P' : UpperTheory.V.TR.CuspSub M n} (h : Rel s P P') (φ : P.V) :
    pre s φ.1.1 ∈ UpperTheory.V.TR.Sm M n := by
  obtain ⟨ψ, -, e⟩ := h.fwd φ.1 φ.2
  rw [← e]
  exact ψ.2
def tT {s : Ad M ≃+* Ad M} {P P' : UpperTheory.V.TR.CuspSub M n} (h : Rel s P P') : P.V →ₗ[ℂ] P'.V where
  toFun φ := ⟨⟨pre s φ.1.1, pre_memSm h φ⟩, by
    obtain ⟨ψ, hψ, e⟩ := h.fwd φ.1 φ.2
    have e' : ψ = ⟨pre s φ.1.1, pre_memSm h φ⟩ := Subtype.ext e
    exact e' ▸ hψ⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (funext fun _ => rfl))
  map_smul' _ _ := Subtype.ext (Subtype.ext (funext fun _ => rfl))
end Glob
end UpperTheory.CBC.SatakeConjugationGLMap


