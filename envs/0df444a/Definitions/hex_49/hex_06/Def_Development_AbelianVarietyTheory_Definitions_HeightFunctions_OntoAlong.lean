-- Prove2me | Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
-- name    : Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:32:12.291303+00:00
-- url     : https://prove2.me/theorems/4906e076-0d01-5d9d-a176-906d69426fcf
-- title:
--   Onto Along
-- statement:
--   Definitions and structural lemmas for Onto Along, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/OntoAlong.lean

import Mathlib
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_RunsAlong
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ed.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RatInEig
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_1f.hex_b4.Thm_Formalism_FourierDecayAlt_P_A6x4_small
import Theorems.hex_1f.hex_74.Thm_Formalism_FourierDecayAlt_P_A6x7_small
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_b2.hex_0c.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_small
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_1f.hex_d7.Thm_Formalism_IndefR_LatticeTransfer_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_f0.Thm_Formalism_L2_NChoicePick_tied
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGC_core
import Theorems.hex_82.hex_41.Thm_Formalism_L2_SG_Pf_VanishNConj_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_ef.hex_a0.Thm_GlobalTheory_BigTop_PtAt_Ties_small
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_36.hex_cd.Thm_GlobalTheory_EX_OB_ChGood_level
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ce.hex_ee.Thm_GlobalTheory_GLq_LabelModel_level
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_4e.hex_42.Thm_GlobalTheory_Glob_PerTie_data
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Mem_Top_Ctx_Good_level
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_ParamLabel_Labels_series
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_b1.hex_32.Thm_P2M_PI_UnitaryGroupMassFormula_TayInvPow_main__b5d589cc85a4
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_e6.hex_87.Thm_P2M_UpperTheory_Reformulated_B_CommonEigenvectorInInvariantSubmodule_exists_common_eigenvector__427db1b2b1fd
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_02.hex_5c.Thm_P2M_UpperTheory_Reformulated_B_DoubleSumDiagonalOffDiagonal_main__4b070f59598e
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_19.Thm_P2M_UpperTheory_Reformulated_B_NormLeOneOfMonicRoot_norm_le_one_of_monic_root__86b9da74710a
import Theorems.hex_54.hex_61.Thm_P2M_UpperTheory_Reformulated_B_OneParameterGroupDifferentiableAtZero_main__3d69916e5d32
import Theorems.hex_a7.hex_f0.Thm_P2M_UpperTheory_Reformulated_B_Qe29_aux3__d512ddf68d0d
import Theorems.hex_72.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_Qe29_isotypic_stable_gl_operator__5e779e4dc8f2
import Theorems.hex_34.hex_5a.Thm_P2M_UpperTheory_Reformulated_B_Qf30_aux3__19f76c723558
import Theorems.hex_c0.hex_6b.Thm_P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027
import Theorems.hex_de.hex_4a.Thm_P2M_UpperTheory_Reformulated_B_Qf7_aux2__61345cdc13ec
import Theorems.hex_7e.hex_33.Thm_P2M_UpperTheory_Reformulated_B_Qf7_weight_components_mem_invariant__b20c2af41533
import Theorems.hex_3b.hex_84.Thm_P2M_UpperTheory_Reformulated_B_Qh28_aux3__7424f9eac492
import Theorems.hex_f0.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qh28_isotypic_stable_operator__eba46ace8303
import Theorems.hex_bf.hex_f4.Thm_P2M_UpperTheory_Reformulated_B_Qi25_sum__8f7927b3f793
import Theorems.hex_64.hex_82.Thm_P2M_UpperTheory_Reformulated_B_Qi39_det_norm_le__ef491038fe38
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
import Theorems.hex_28.hex_99.Thm_P2M_UpperTheory_Reformulated_B_Qk30_aux3__df6134d3b073
import Theorems.hex_9d.hex_d9.Thm_P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_6e.hex_e3.Thm_P2M_coeffInversePowerFacts__edc161e1953a
import Theorems.hex_ef.hex_88.Thm_PI_ScalarPairDr_W_core
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_98.hex_e8.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_core
import Theorems.hex_55.hex_75.Thm_PsiCondAllPf_core
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c3.hex_bf.Thm_ReciprocityTheory_L2DbarEstimates_F_choice
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open Formalism.L2.Host (CharFrame HChar TupTied)
open GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug
namespace GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure Side (D : D7) (nch : NChoice D) : Type 1 where
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  Pl0 : Type
  I0 : Type
  T : Type
  A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m
  J : CoreJ D
  [alg : Algebra J.Q.c.F D.what₂.LL]
  R : RealDat3 D A3 J.Q.c.F
  P0 : Subgroup G
  ψ0 : P0 →* D.what₂.LLˣ
  cG : G0 R.Pg D.R.r ≃* G0g D.nd
  v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.toRealDat.MW i σ).Vec
  S : NX.RatDat D.ntw
  YS : NX.NExpRealS R cG S
  cf : CharFrame D
  tp : TupTied D cf nch
attribute [instance] Side.grp Side.fin Side.alg
namespace Side
variable {D : D7} {nch : NChoice D} (s : Side D nch)
def upd (kap : ℝ) (lam : type_of% s.R.lam3) (err : type_of% s.R.err0) : Side D nch :=
  { s with R := (s.R.updS kap lam).withErr err, YS := { s.YS with } }
structure Ties (EX : ErrX D) (xd : ThData D) : Prop where
  frame : s.R.C = s.cf
  tied : Tied EX s.J s.cf
  series : Nonempty (GlobalTheory.SeriesTie.ExportTie s.YS s.v₀)
  level : LevelIs D.nexp (s.R.eG.trans s.cG) s.P0 s.ψ0⁻¹
  data : AllData D.nexp xd.xd0
  psi : Formalism.L2.Host.PsiChoiceCompatible D s.cf nch s.tp
  psiVal : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → (s.tp.psi w).ValuesIn 0 D.what₂.embLL
  small : SmallHas D s.cf
  types : GlobalTheory.DimPartsCompare.TameTie D s.cf.W.om
def Export (xd : ThData D) : Prop :=
  Nonempty (GlobalTheory.SeriesTie.ExportTie s.YS s.v₀) ∧ LevelIs D.nexp (s.R.eG.trans s.cG) s.P0 s.ψ0⁻¹ ∧ AllData D.nexp xd.xd0
def Rays : Prop := ∀ t, GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField (GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.embK D) (GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.tupLevel s.R.toRealDat t)
end Side
abbrev BdPt : BdT := fun _ O c => PtAt O.ex c
def sidePt {D : D7} {O : Obj D} {c : ℝ} (b : BdPt D O c) : Side D O.ex.nch :=
  { G := b.P.Gp, Pl0 := b.P.Pl0, I0 := b.P.I0, T := b.P.T, A3 := b.P.A3, J := b.T, R := b.R, P0 := b.P.P0, ψ0 := b.P.ψ0, cG := b.cG,
    v₀ := b.v₀, S := b.Sx, YS := b.nexp, cf := b.R.C, tp := b.Tp }
def cfPt (D : D7) (O : Obj D) (c : ℝ) (b : BdPt D O c) : BdCF D O c := ⟨b.T, b.R.C⟩
section Wit
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
def sideOf {hL : GlobalTheory.Published.LocalLanglandsGL} (t : RowsT K w Z Wt p0) {nch : NChoice (w.D Z)} (n : NchT w Z Wt nch)
    (c : NCore hL t n) : Side (w.st Z).toD7 nch :=
  { G := _, Pl0 := _, I0 := _, T := _, A3 := _, J := t.r.z.core, R := t.r.z.R, P0 := t.r.z.F.P0, ψ0 := t.r.z.F.ψ0, cG := t.r.z.cG,
    v₀ := t.r.z.geo.v₀, S := _, YS := c.row.nexp, cf := GlobalTheory.Mem.Col2.TC.cf w.I w.l Z, tp := n.tp }
end Wit
def ExpE (hL : GlobalTheory.Published.LocalLanglandsGL) : NExt hL := fun _ _ _ _ _ _ _ _ t _ n xd c =>
  PLift ((sideOf t n c).Export xd) × PUnit.{2}
structure NRead (hL : GlobalTheory.Published.LocalLanglandsGL) (𝒮 : Slots) : Type 2 where
  rd : ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl) (p0 : BaseLevelRowSide (w.D Z))
    (t : RowsT K w Z Wt p0) (nch : NChoice (w.D Z)) (n : NchT w Z Wt nch) (xd : ThData (w.D Z)),
    𝒮.Nx K B f T w Z Wt p0 t nch n xd → NX hL (ExpE hL) K B f T w Z Wt p0 t nch n xd
def HasExp {hL : GlobalTheory.Published.LocalLanglandsGL} (E : NExt hL) : Prop :=
  ∀ K B f T w Z Wt p0 t nch n xd c, E K B f T w Z Wt p0 t nch n xd c → Nonempty (ExpE hL K B f T w Z Wt p0 t nch n xd c)
def NRead.of {hL : GlobalTheory.Published.LocalLanglandsGL} (Rx : RPosition) {E : NExt hL} (h : HasExp E) (Sx : SPosition) (Ox : OComponent₂) :
    NRead hL ⟨Rx, NX hL E, Sx, Ox⟩ :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ y => ⟨y.1, Classical.choice (h _ _ _ _ _ _ _ _ _ _ _ _ _ y.2)⟩⟩
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {𝒮 : Slots}
def sideW (ν : NRead hL 𝒮) {K : Ctx} (p : WPt 𝒮 K) : Side (p.w.D p.Z) p.O.ex.nch :=
  sideOf p.x.what₂ p.x.n (ν.rd _ _ _ _ _ _ _ _ _ _ _ _ p.x.nx).1
def pinPt (ν : NRead hL 𝒮) : PinT 𝒮 BdPt := fun _ p _ b => ∃ kap lam err, sidePt b = (sideW ν p).upd kap lam err
def RayRec (D : D7) (nch : NChoice D) : Prop :=
  ∀ (w : D.what₂.places.Pl) (S : Finset (Pl D.host.E)),
    (∀ P ∈ S, (((D.host.pde * D.host.pde' : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal ∧ (Nat.card (kP P)).Prime) ∨
      (D.what₂.muAt w ≠ D.what₂.mu0 ∧ P ∈ nch.Q w)) →
    GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField (GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.embK D)
      (D.host.g 0 * D.host.g 1 * ∏ q ∈ S.image (fun P => Nat.card (kP P)), q)
def RayPosition : V4.Slot := fun _ X _ _ c => RayRec X.toD7 c.O.nch
def TiesB : BdP BdPt := fun _ O _ b => (sidePt b).Ties O.ex.errX O.ex.xd ∧ (sidePt b).Rays
def MoreAlong (𝒜 : FamClass) (σ : RawSel BdPt 𝒜) : Prop :=
  Closed (W3 𝒜) fun Fm _ => ∀ hc : 𝒜 Fm, ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
    SingleIndexPlacesAreTwisted (σ Fm hc x hx i) → More (σ Fm hc x hx i)
def RowsAlong (𝒜 : FamClass) (σ : RawSel BdPt 𝒜) : Prop :=
  Closed (W3 𝒜) fun Fm _ => ∀ hc : 𝒜 Fm, ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, (σ Fm hc x hx i).Rows
def OntoAlong (𝒜 : FamClass) (σ : RawSel BdPt 𝒜) : Prop :=
  Closed (W3 𝒜) fun Fm CH => ∀ hc : 𝒜 Fm, ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ (i : Fm.Ix x) (C : ℝ),
    C0 ≤ C → DIVinN Fm → ((σ Fm hc x hx i).S false).ON ((σ Fm hc x hx i).N C CH)
end GlobalTheory.PlugPt
end


