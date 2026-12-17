-- Prove2me | Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneCokernelKilled
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneCokernelKilled
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:37.395776+00:00
-- url     : https://prove2.me/theorems/6f172516-79f3-5c12-8edd-1cbec2b0a3e1
-- title:
--   Rank One Cokernel Killed
-- statement:
--   Definitions and structural lemmas for Rank One Cokernel Killed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneCokernelKilled.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_57.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomOfSecSecPowAppChartSec
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassIsoInvariant
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_38.hex_09.Thm_GlobalTheory_ChartFrames_exists_frames
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_Ex_ThetaDescent_exists_affine
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_16.hex_45.Thm_GlobalTheory_HolHom_exists_affine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_0f.hex_27.Thm_GlobalTheory_IntegralCombination_exists_eq_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_KS_PtDual_exists_affine
import Theorems.hex_3d.hex_f4.Thm_GlobalTheory_LinePow_eq_of_smul_eq
import Theorems.hex_f4.hex_d7.Thm_GlobalTheory_LinePow_exists_eq_smul
import Theorems.hex_9d.hex_78.Thm_GlobalTheory_LinePow_isFrame_frm
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_LinePow_isVB_powMod
import Theorems.hex_79.hex_7d.Thm_GlobalTheory_LinePow_powHom_app_frm
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_b8.hex_3e.Thm_GlobalTheory_PushInv_exists_affine
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_db.hex_65.Thm_GlobalTheory_Retract_exists_affine
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_29.hex_07.Thm_GlobalTheory_SS_WeakNeronEx_exists_affine
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_22.hex_b3.Thm_GlobalTheory_ThetaAffineGlue_exists_affine
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_87.hex_46.Thm_GlobalTheory_ThetaCoset_exists_eq_smul
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_ThetaUnit_exists_eq_smul
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_VB_IsVB_exists_affine
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_VB_isFrame_of_basis
import Theorems.hex_e8.hex_cb.Thm_GlobalTheory_Vanishing_exists_affine
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_Weight_StrictPos_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c8.hex_b0.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_eq_smul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LinePow
section Scheme
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB (IsVB IsFrame Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul resM_self app_resM)
open GlobalTheory.QCoh (pullbackSections)
variable {X Y : Scheme.{0}}
theorem isUnit_of_isFrame {E : X.Modules} {U : X.Opens} {e e' : Fin 1 → Γ(E, U)} (he : IsFrame e)
    (he' : IsFrame e') {a : Γ(X, U)} (h : e' 0 = a • e 0) : IsUnit a := by
  obtain ⟨b, hb⟩ := exists_eq_smul he' le_rfl (e 0)
  rw [resM_self, h, smul_smul] at hb
  refine IsUnit.of_mul_eq_one_right b (eq_of_smul_eq he le_rfl ?_)
  rw [resM_self, one_smul, ← hb]
theorem isFrame_of_isUnit {E : X.Modules} {U : X.Opens} {e e' : Fin 1 → Γ(E, U)} (he : IsFrame e)
    {a : Γ(X, U)} (ha : IsUnit a) (h : ∀ i, e' i = a • e i) : IsFrame e' :=
  GlobalTheory.VB.isFrame_of_basis (fun V hV => (he.basis hV).isUnitSMul (w := fun _ => resG X hV a)
    fun _ => ha.map _) fun V hV i => by
      rw [Module.Basis.isUnitSMul_apply, IsFrame.basis_apply, h, resM_smul]
theorem exists_frames {E E' : X.Modules} (hE : IsVB E 1) (hE' : IsVB E' 1) (ψ : E' ⟶ E) (x : X) :
    ∃ (U : X.Opens) (e : Fin 1 → Γ(E, U)) (e' : Fin 1 → Γ(E', U)) (_ : IsFrame e) (_ : IsFrame e')
      (a : Γ(X, U)), x ∈ U ∧ ψ.app U (e' 0) = a • e 0 := by
  obtain ⟨U, e, hx, he⟩ := hE x
  obtain ⟨V, e', -, hx', hle, he'⟩ := hE'.exists_affine hx
  obtain ⟨a, ha⟩ := exists_eq_smul he hle (ψ.app V (e' 0))
  exact ⟨V, _, e', he.res hle, he', a, hx', ha⟩
theorem powHom_app_frm_self {E E' : X.Modules} (hE : IsVB E 1) (hE' : IsVB E' 1) (ψ : E' ⟶ E) (n : ℕ)
    {U : X.Opens} {e : Fin 1 → Γ(E, U)} {e' : Fin 1 → Γ(E', U)} (he : IsFrame e) (he' : IsFrame e')
    {a : Γ(X, U)} (ha : ψ.app U (e' 0) = a • e 0) (i j : Fin 1) :
    (powHom hE hE' ψ n).app U (frm hE' n ⟨U, e', he'⟩ i) = a ^ n • frm hE n ⟨U, e, he⟩ j := by
  have := powHom_app_frm hE hE' ψ n ⟨U, e, he⟩ ⟨U, e', he'⟩ (V := U) le_rfl le_rfl (a := a)
    (by rw [resM_self, resM_self]; exact ha) i j
  rwa [resM_self, resM_self] at this
theorem pullback_map_app_of_eq_smul (f : Y ⟶ X) {F G : X.Modules} (φ : F ⟶ G) {U : X.Opens}
    {s : Γ(F, U)} {t : Γ(G, U)} {a : Γ(X, U)} (h : φ.app U s = a • t) {T : Y.Opens}
    (hT : T ≤ f ⁻¹ᵁ U) : ((Scheme.Modules.pullback f).map φ).app T (pullbackSections f F hT s) =
      f.appLE U T hT a • pullbackSections f G hT t := by
  rw [QCoh.pullback_map_app_pullbackSections, h, QCoh.pullbackSections_smul]
theorem isIso_pullback_powHom (f : Y ⟶ X) {E E' : X.Modules} (hE : IsVB E 1) (hE' : IsVB E' 1)
    (ψ : E' ⟶ E) [IsIso ((Scheme.Modules.pullback f).map ψ)] (n : ℕ) :
    IsIso ((Scheme.Modules.pullback f).map (powHom hE hE' ψ n)) := by
  have := hE.isQuasicoherent
  have := hE'.isQuasicoherent
  have := (isVB_powMod hE n).isQuasicoherent
  have := (isVB_powMod hE' n).isQuasicoherent
  refine GlobalTheory.VB.isIso_of_frames (ι := Fin 1) _ fun y => ?_
  obtain ⟨U, e, e', he, he', a, hx, ha⟩ := exists_frames hE hE' ψ (f y)
  have hu : IsUnit (f.appLE U _ le_rfl a) := isUnit_of_isFrame (he.pullback f)
    ((he'.pullback f).map_iso ((Scheme.Modules.pullback f).map ψ))
    (pullback_map_app_of_eq_smul f ψ ha le_rfl)
  refine ⟨f ⁻¹ᵁ U, _, hx, (isFrame_frm hE' n ⟨U, _, he'⟩).pullback f,
    isFrame_of_isUnit ((isFrame_frm hE n ⟨U, _, he⟩).pullback f) (a := f.appLE U _ le_rfl (a ^ n))
      (by rw [map_pow]; exact hu.pow n) fun i => ?_⟩
  exact pullback_map_app_of_eq_smul f _ (powHom_app_frm_self hE hE' ψ n he he' ha i i) le_rfl
variable {f g : Y ⟶ X} {n : ℕ} (hU : ∀ U : X.Opens, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
  (hfg : ∀ (U : X.Opens) (T : Y.Opens) (h : T ≤ f ⁻¹ᵁ U) (a : Γ(X, U)),
    g.appLE U T (h.trans (hU U)) a = f.appLE U T h a ^ n)
end Scheme
section Model
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB (IsVB IsFrame Chart det)
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.Vert.Model (GenIso FlagPair)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}
  {E E' : B.X.Modules} (hE : IsVB E 1) (hE' : IsVB E' 1) (ψ : E' ⟶ E)
end Model
end GlobalTheory.LinePow
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains


