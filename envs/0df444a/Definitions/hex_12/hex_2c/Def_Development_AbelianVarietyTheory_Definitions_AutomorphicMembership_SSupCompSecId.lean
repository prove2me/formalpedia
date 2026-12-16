-- Prove2me | Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:42.087743+00:00
-- url     : https://prove2.me/theorems/122c1208-056c-57e7-b738-19408a9a58b1
-- title:
--   SSup Comp Sec Id
-- statement:
--   Definitions and structural lemmas for SSup Comp Sec Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SSupCompSecId.lean

import Mathlib
import Definitions.hex_6e.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomAppHomOfRestrictImage
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChtTrueYEta
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_d2.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullbackAndTensorModule
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictionPoincareBundle
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostUnitAddConjEqOne
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackPtC
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocalization
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_6c.hex_8d.Thm_GlobalTheory_LocM_Bdy_IsReading_pos
import Theorems.hex_49.hex_9d.Thm_GlobalTheory_LocM_SharedLaws_lawSt
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_LocM_Thg_Sec_IsBasis_ne_zero
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_87.hex_48.Thm_GlobalTheory_PtNorm_isVB_homMod
import Theorems.hex_08.hex_86.Thm_GlobalTheory_PtNorm_nrmSet_iso
import Theorems.hex_14.hex_45.Thm_GlobalTheory_PtNorm_sSup_compSec_eq
import Theorems.hex_4e.hex_90.Thm_GlobalTheory_PtNorm_sSup_compSec_mul
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_d3.hex_c2.Thm_GlobalTheory_ShFam_Pad_BCEx_compat
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_VB_isFrame_one
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.LocM.AllPrimesCheck
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
def flg0 (ct : At S κ p) : FlgSt ct := ⟨fun _ => Unit, fun _ _ => ct.YY, (), rfl⟩
def frm0 (ct : At S κ p) : FrmSt ct where
  nrmRef l f y := ct.nrm (ct.Lb l) f y
  LieV _ := PUnit
  lieL _ := ⊤
  eig _ _ := ⊤
  Wst _ _ _ := ⊤
  Wst_le _ _ _ := le_rfl
  taut _ _ _ := (⊤ : Submodule _ PUnit).toAddSubgroup ⊓ ⊤
  taut_eq _ _ _ := rfl
  nrmIn l f y _ := ct.nrm (ct.Lb l) f y
  nrmRef_def _ _ _ := rfl
  nrm_Lb_def _ _ _ := rfl
def fj0 (ct : At S κ p) : FJSt ct := ⟨Empty, fun _ => Empty, fun _ _ t => t.elim⟩
def jet0 (ct : At S κ p) (un : UniSt ct) (tg : ThgSt ct un) : JetSt ct un tg where
  Jet _ _ _ _ := PUnit
  intJet _ _ _ _ := ⊤
  jet _ _ _ _ := 0
  FB _ _ _ _ := PUnit
  nB _ := 0
  sgc _ _ _ _ := 0
  trB _ _ _ _ _ := LinearEquiv.refl _ _
  trB_norm _ _ _ _ _ _ := rfl
  jX _ _ _ _ _ := 0
  intJet_free _ _ _ _ := ⟨0, Module.Basis.empty _, fun _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩⟩
  jX_int _ _ _ _ _ _ _ := trivial
  jet_fourier _ _ _ _ _ _ _ := ⟨∅, fun _ _ => ⟨0, trivial, Subsingleton.elim _ _⟩⟩
def evl0 (ct : At S κ p) : EvlSt ct where
  LieGt _ _ := PUnit
  LieB _ _ := PUnit
  LieT _ _ := PUnit
  resB _ _ := 0
  incT _ _ := 0
  kapGt _ _ _ _ := 0
  kapB _ _ _ _ := 0
  Harm _ := Empty
  SecP _ := Empty
  evA _ h := h.elim
  evGt _ h := h.elim
section Ratio
open AlgebraicGeometry CategoryTheory GlobalTheory.VB GlobalTheory.PtNorm
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.Twist (resM)
variable (ct : At S κ p) {Z : ct.Mdl} {F₁ F₂ : ct.Sh Z}
def hSh (F₁ F₂ : ct.Sh Z) : ct.Sh Z := Z.ofMod (homMod F₁.toMod F₂.toMod)
def hSec (φ : ct.GIso F₁ F₂) : ct.Sec (hSh ct F₁ F₂) :=
  (ct.ofModIso (isVB_homMod φ.isInv_left φ.isInv_right)).inv.app _ (compSec (𝟙 _) φ.iso.hom)
theorem nrm_hSec (φ : ct.GIso F₁ F₂) (y : ct.Pt Z) :
    ct.nrm (hSh ct F₁ F₂) (hSec ct φ) y = sSup (nrmSet y.z (homMod F₁.toMod F₂.toMod) (compSec (𝟙 _) φ.iso.hom)) :=
  congrArg sSup (nrmSet_iso y.z (ct.ofModIso (isVB_homMod φ.isInv_left φ.isInv_right)).symm _)
theorem nrm_hSec_pos (φ : ct.GIso F₁ F₂) (y : ct.Pt Z) : 0 < ct.nrm (hSh ct F₁ F₂) (hSec ct φ) y ∧
    ct.nrm (hSh ct F₂ F₁) (hSec ct φ.symm) y = (ct.nrm (hSh ct F₁ F₂) (hSec ct φ) y)⁻¹ := by
  have := IsVB.isFiniteQC φ.isInv_left
  have := IsVB.isFiniteQC φ.isInv_right
  rw [nrm_hSec, nrm_hSec]
  exact sSup_compSec_mul y.z ct.hp.ne_zero φ.isInv_left φ.isInv_right _ _ (IsVB.restrict φ.isInv_right _) φ.iso
def vr (φ : ct.GIso F₁ F₂) (y : ct.Pt Z) : ℝ := -Real.logb p (ct.nrm (hSh ct F₁ F₂) (hSec ct φ) y)
theorem nrm_eq_vr (φ : ct.GIso F₁ F₂) (y : ct.Pt Z) :
    ct.nrm (hSh ct F₁ F₂) (hSec ct φ) y = (p : ℝ) ^ (-(vr ct φ y)) := by
  rw [vr, neg_neg, Real.rpow_logb (Nat.cast_pos.2 ct.hp.pos) (by exact_mod_cast ct.hp.one_lt.ne')
    (nrm_hSec_pos ct φ y).1]
theorem sSup_compSec_id {X : Scheme.{0}} {F G : X.Modules} {C : Formalism.MainNotions.DIV.Cons.SCF p}
    (z : Sp (Formalism.MainNotions.DIV.Cons.intO C.S) ⟶ X) (hp : p ≠ 0) (hF : IsVB F 1) [IsFiniteQC G] {u : Γ(F, ⊤)}
    (hu : GlobalTheory.VB.IsFrame fun _ : Fin 1 => u)
    (φ : F.restrict (GlobalTheory.PtNorm.gen X p).ι ≅ G.restrict (GlobalTheory.PtNorm.gen X p).ι) :
    sSup (nrmSet z G (homApp (homOfRestrict φ.hom) le_rfl (resM F le_top u))) =
      sSup (nrmSet z (homMod F G) (compSec (𝟙 _) φ.hom)) :=
  sSup_compSec_eq z hp hF _ hu φ
def oS : ct.Sh ct.Xm := ct.Xm.ofMod (structureModule ct.Xm.X)
def oU : Γ((oS ct).toMod, ⊤) := (ct.ofModIso (isVB_structureModule ct.Xm.X)).inv.app ⊤ (oneSec ⊤)
def shf0 : ShfSt ct where
  vrat := vr ct
  SES _ := Unit
  ExactMod _ _ := True
  homSh := hSh ct
  homSh_inv _ _ h₁ h₂ := (isVB_homMod h₁ h₂).of_iso (ct.ofModIso (isVB_homMod h₁ h₂)).symm
  isoSec := hSec ct
  nrm_isoSec := nrm_eq_vr ct
  isoSymm := At.GIso.symm
  vrat_symm φ y := by rw [vr, vr, (nrm_hSec_pos ct φ y).2, Real.logb_inv]
  oX := oS ct
  oX_inv := (isVB_structureModule _).of_iso (ct.ofModIso (isVB_structureModule ct.Xm.X)).symm
  secOf φ := homApp (homOfRestrict φ.iso.hom) le_rfl (resM _ le_top (oU ct))
  nrm_secOf φ y := by
    have := IsVB.isFiniteQC φ.isInv_right
    rw [← nrm_eq_vr, nrm_hSec]
    exact sSup_compSec_id y.z ct.hp.ne_zero φ.isInv_left
      ((isFrame_one ⊤).map_iso (ct.ofModIso (isVB_structureModule ct.Xm.X)).inv) φ.iso
end Ratio
def htm0 (ct : At S κ p) (hq : HTpSt ct) : HTmSt ct (shf0 ct) hq where
  IsHTBlowup _ _ := False
  eOmP _ _ _ := ⟨0, 0, 0, 0, 0⟩
  htSES _ _ := ()
  BT _ := Unit
  extA _ := False
  compat _ _ := False
  HTn _ := Empty
  htEval h := h.elim
  htIdl h := h.elim
  IsHTBlowup_def _ _ _ := ⟨False.elim, fun ⟨h, _⟩ => h.elim⟩
  wFib h := h.elim
  omSh _ := ⟨0, 0, 0, 0, 0⟩
  omPat _ := ⊥
  omPat_def _ _ _ h := h.elim
  BPt _ := Empty
  bfld y := y.elim
  OmB _ := PUnit
  obMod y := y.elim
  omB y := y.elim
  omPB y := y.elim
  eOmB y := y.elim
  eB y := y.elim
def crd0 (ct : At S κ p) : CrDSt ct where
  nefQ _ := True
  Crv := Empty
  eDeg c := c.elim
  Pm c := c.elim
  Pm_nonneg c := c.elim
  degLie c := c.elim
  degLdR c := c.elim
  CrvQ := Empty
  degGrQ c := c.elim
  nefQ_def _ := ⟨fun _ c => c.elim, fun _ => trivial⟩
  degGrD c := c.elim
  degLdR_def c := c.elim
  degLie_f c := c.elim
  degLie_alt c := c.elim
  eDeg_def _ c := c.elim
  Pm_head c := c.elim
  Pm_tail c := c.elim
def crh0 (ct : At S κ p) : CrHSt ct (flg0 ct) where
  nefHT _ _ := True
  descK _ _ := False
  bdryLoci _ := True
  htFlags _ := ()
  YsP _ := Empty
  ysBd x := x.elim
  FlP := Empty
  hFl x := x.elim
  FlCl := Empty
  flMem x := x.elim
  flDim x := x.elim
  Sum1 := Empty
  locus x := x.elim
  bdryLoci_def _ := ⟨fun _ => ⟨∅, Set.finite_empty, fun x => x.elim, fun x => x.elim⟩, fun _ => trivial⟩
  CrvS _ := Empty
  degGr c := c.elim
  nefHT_def _ _ := ⟨fun _ c => c.elim, fun _ => trivial⟩
def stages0 (ct : At S κ p) : Stages ct where
  lw := SharedLaws.lawSt D A N j S κ p ct
  mo := motTrue ct
  sh := shf0 ct
  fg := flg0 ct
  fr := frm0 ct
  ch := chtTrue ct
  tr := torTrue ct
  fj := fj0 ct
  un := uniTrue ct
  tb := thbTrue ct
  ky := keyTrue ct
  bd := bdyTrue ct
  tg := thgTrue ct
  jt := jet0 ct _ _
  ev := evl0 ct
  hq := htpTrue ct
  hm := htm0 ct _
  cd := crd0 ct
  cr := crh0 ct
def stFam0 (S : Sig A N j) (κ : Lv A) : StFam S κ := ⟨stages0, alpOf D, fun _ => rfl⟩
variable (F : StFam S κ) (cts : Ats S κ)
end GlobalTheory.LocM.AllPrimesCheck


