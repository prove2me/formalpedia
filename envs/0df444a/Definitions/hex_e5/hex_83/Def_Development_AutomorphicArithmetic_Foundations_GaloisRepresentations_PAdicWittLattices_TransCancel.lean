-- Prove2me | Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:06.872337+00:00
-- url     : https://prove2.me/theorems/e5831305-5074-5efd-9d5e-0d158b2957c8
-- title:
--   Trans Cancel
-- statement:
--   Definitions and structural lemmas for Trans Cancel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/TransCancel.lean

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_2f.hex_66.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IntegOfMem
import Definitions.hex_3c.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LevDefs
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_65.hex_23.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_mul
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e4.hex_05.Thm_GlobalTheory_TorusCube_HasVal_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_UPel_HT_Hecke_IsHecke_eta
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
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
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_7e.hex_f7.Thm_UpperTheory_Gal_G3_Tower_admitted_mul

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo (Lv IsTrans Integ KS Mem FEt)
open scoped TensorProduct
universe u
namespace UpperTheory.Gal.G3
section Defs
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G) {R : Type} [CommRing R] [Algebra ℚ R]
  {gb : GBase D.toG R}
def AdmK (N' N : ℕ) (h : G.GAf) : Prop := ∀ u ∈ L.KN N', h * u * h⁻¹ ∈ L.KN N
def mul (h : G.GAf) : AfP p := (((h : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p)
def IsMult (a : AfP p) (c : ℕ) : Prop := ∃ t t' : AfP p, IsIntAf t ∧ IsIntAf t' ∧ t * t' = 1 ∧ a = (c : AfP p) * t
def Ind {S : Scheme.{0}} {s : S ⟶ Sp R} {N : ℕ} (o : GObj gb N s) {k : Type} [Field k] {t : Sp k ⟶ S}
    (I : Int.Geo.TIso o t) : Prop := ∀ y, toUnit _ ≫ o.eta y = I.ev N y
def Rel {S : Scheme.{0}} {s : S ⟶ Sp R} {N N' : ℕ} {o' : GObj gb N' s} {o : GObj gb N s} {k : Type} [Field k] {t : Sp k ⟶ S}
    (I : Int.Geo.TIso o' t) (J : Int.Geo.TIso o t) (ψ : o'.A ⟶ o.A) (h : G.GAf) : Prop :=
  ∀ n : ℕ, 0 < n → n.Coprime p → ∀ x y : D.La,
    I.ev n x ≫ ψ = J.ev n y ↔ ∃ v ∈ LaHat D, L.actG h (inAf D x) = inAf D y + n • v
def Wit (h : G.GAf) {N N' : ℕ} (X' : GenModel gb N') (X : GenModel gb N) (π : X'.X ⟶ X.X)
    (Φ : X'.univ.A.left ⟶ X.univ.A.left) : Prop :=
  π ≫ X.s = X'.s ∧ ∃ (o : GObj gb N X'.s) (ψ : X'.univ.A ⟶ o.A) (φ : GObjMap o X.univ π),
    IsTrans L h X'.univ o ψ ∧ Φ = ψ.left ≫ φ.φ
theorem Wit.w {L : Link D G} {h : G.GAf} {N N' : ℕ} {X' : GenModel gb N'} {X : GenModel gb N} {π : X'.X ⟶ X.X}
    {Φ : X'.univ.A.left ⟶ X.univ.A.left} (H : Wit L h X' X π Φ) : Φ ≫ X.univ.A.hom = X'.univ.A.hom ≫ π := by
  obtain ⟨-, o, ψ, φ, -, rfl⟩ := H
  rw [Category.assoc, φ.cart.1.w, ← Category.assoc, Over.w]
variable (D) in

def IsSys (f : ℕ → D.La →+ D.La) (u : ℕ → ℤ) (c k : ℕ) : Prop :=
  c.Coprime p ∧ k.Coprime p ∧ c ∣ k ^ 2 ∧
  (∀ n, 0 < n → n.Coprime p → ∀ (a : D.O) (x : D.La), ∃ z, f n (a • x) = a • f n x + n • z) ∧
  (∀ n m, 0 < n → 0 < m → (n * m).Coprime p → (∀ x, ∃ z, f (n * m) x = f n x + n • z) ∧ (n : ℤ) ∣ u (n * m) - u n) ∧
  (∀ n, 0 < n → n.Coprime p → IsCoprime (u n) (n : ℤ) ∧ ∀ x y, (n : ℤ) ∣ D.EF (f n x) (f n y) - c * u n * D.EF x y) ∧
  (∀ n, 0 < n → n.Coprime p → ∀ x, ∃ y z, f n y = k • x + n • z)
end Defs
def NuInt : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf), Integ L h → IsIntAf (mul h)
def MultBasic : Prop := ∀ (p : ℕ) [Fact p.Prime],
  (∀ (a : AfP p) (c c' : ℕ), c.Coprime p → c'.Coprime p → IsMult a c → IsMult a c' → c = c') ∧
  (∀ (a a' : AfP p) (c c' : ℕ), IsMult a c → IsMult a' c' → IsMult (a * a') (c * c')) ∧
  ∀ (D : Datum p) (G : HTGroup p) (L : Link D G), ∀ u ∈ L.KN 1, IsMult (mul u) 1
def KNBasic : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (N : ℕ),
  (∀ k ∈ L.KN 1, AdmK L N N k) ∧ (∀ g : G.GAf, ∃ c : ℕ, c.Coprime p ∧ AdmK L (N * c) N g) ∧
  ∀ M : ℕ, 0 < N → 0 < M → (L.KN M).relIndex (L.KN N) ≠ 0
def SysOf : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf), Integ L h →
  ∃ (f : ℕ → D.La →+ D.La) (u : ℕ → ℤ) (c k : ℕ), IsSys D f u c k ∧ IsMult (mul h) (k ^ 2 / c) ∧
    (∀ v ∈ LaHat D, k • L.actG h⁻¹ v ∈ LaHat D) ∧ ∀ n, 0 < n → n.Coprime p → ∀ x, ∃ w ∈ LaHat D, L.actG h (inAf D (f n x)) = k • inAf D x + n • w
def AdmOf : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf) (k N : ℕ), Integ L h → 0 < k →
  (∀ v ∈ LaHat D, k • L.actG h⁻¹ v ∈ LaHat D) → AdmK L (N * k) N h
def KNCong : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (N : ℕ), 0 < N → N.Coprime p →
  ∀ u ∈ L.KN 1, (∀ x : D.La, ∃ w ∈ LaHat D, L.actG u (inAf D x) = inAf D x + N • w) → u ∈ L.KN N
def GSimOf : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), ∀ u ∈ L.KN 1,
  ∃ g : UpperTheory.Lev.GSim D.toG, ∀ n, 0 < n → n.Coprime p → ∀ x, ∃ w ∈ LaHat D, L.actG u (inAf D x) = inAf D (g.f n x) + n • w
def RelComp : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N₁ N₂ N₃ : ℕ) (o₁ : GObj gb N₁ s) (o₂ : GObj gb N₂ s) (o₃ : GObj gb N₃ s)
  (k : Type) [Field k] (t : Sp k ⟶ S) (I₁ : Int.Geo.TIso o₁ t) (I₂ : Int.Geo.TIso o₂ t) (I₃ : Int.Geo.TIso o₃ t)
  (ψ₁ : o₁.A ⟶ o₂.A) (ψ₂ : o₂.A ⟶ o₃.A) (h₁ h₂ : G.GAf), IsMonHom ψ₁ → IsMonHom ψ₂ → Integ L h₂ →
  Rel L I₁ I₁ (𝟙 _) 1 ∧ (Rel L I₁ I₂ ψ₁ h₁ → Rel L I₂ I₃ ψ₂ h₂ → Rel L I₁ I₃ (ψ₁ ≫ ψ₂) (h₂ * h₁))
def TateDiff : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N : Lv p) (o : GObj gb N.1 s) (k : Type) [Field k] [IsAlgClosed k]
  (t : Sp k ⟶ S) (I J : Int.Geo.TIso o t), Ind o I → Ind o J → ∃ u ∈ L.KN N.1, Rel L I J (𝟙 _) u
def TateTwist : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N : Lv p) (o : GObj gb N.1 s) (k : Type) [Field k]
  (t : Sp k ⟶ S) (I : Int.Geo.TIso o t), Ind o I → ∀ u ∈ L.KN N.1, ∃ J : Int.Geo.TIso o t, Ind o J ∧ Rel L I J (𝟙 _) u
def FullOf : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N : ℕ) (o : GObj gb N s) (k : Type) [Field k] [IsAlgClosed k]
  (t : Sp k ⟶ S) (J : TateIsoO D k (Over.mk t ⟶ o.A) (fun c g => g ≫ o.act.act c)
    (fun n g g' z => Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) n g g' (unitOn z))),
  ∃ I : Int.Geo.TIso o t, ∀ n, 0 < n → n.Coprime p → ∀ x, I.ev n x = J.ev n x
def RelArith : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N N' : ℕ) (o' : GObj gb N' s) (o : GObj gb N s) (K : Type) [Field K]
  (t : Sp K ⟶ S) (I : Int.Geo.TIso o' t) (J : Int.Geo.TIso o t) (ψ : o'.A ⟶ o.A) (h : G.GAf) (f : ℕ → D.La →+ D.La) (u : ℕ → ℤ)
  (c k : ℕ), IsMonHom ψ → Integ L h → IsSys D f u c k →
  (∀ n, 0 < n → n.Coprime p → ∀ x, ∃ w ∈ LaHat D, L.actG h (inAf D (f n x)) = k • inAf D x + n • w) →
  (∀ n, 0 < n → n.Coprime p → ∀ x, J.ev n x = I.ev (n * k) (f (n * k) x) ≫ ψ) → Rel L I J ψ h
def TransSelf : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N : Lv p),
  (∀ (o : GObj gb N.1 s), ∀ u ∈ L.KN N.1, IsTrans L u o o (𝟙 _)) ∧
  ∀ (c : ℕ) (hN : 0 < N.1) (hc : 0 < c) (o : GObj gb (N.1 * c) s), IsTrans L 1 o (o.forgetMul hN hc) (𝟙 o.A)
def TransComp : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N₁ : ℕ) (N₂ N₃ : Lv p) (o₁ : GObj gb N₁ s) (o₂ : GObj gb N₂.1 s)
  (o₃ : GObj gb N₃.1 s) (ψ₁ : o₁.A ⟶ o₂.A) (ψ₂ : o₂.A ⟶ o₃.A) (h₁ h₂ : G.GAf), Integ L h₂ → AdmK L N₂.1 N₃.1 h₂ →
  IsTrans L h₁ o₁ o₂ ψ₁ → IsTrans L h₂ o₂ o₃ ψ₂ → IsTrans L (h₂ * h₁) o₁ o₃ (ψ₁ ≫ ψ₂)
def HomPull : Prop := ∀ (G₀ : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase G₀ R) (S S' : Scheme.{0}) (s : S ⟶ Sp R)
  (s' : S' ⟶ Sp R) (f : S' ⟶ S) (N₁ N₂ : ℕ) (o₁ : GObj gb N₁ s) (o₂ : GObj gb N₂ s) (o₁' : GObj gb N₁ s') (o₂' : GObj gb N₂ s')
  (m₁ : GObjMap o₁' o₁ f) (m₂ : GObjMap o₂' o₂ f) (ψ : o₁.A ⟶ o₂.A), ∃ ψ' : o₁'.A ⟶ o₂'.A, ψ'.left ≫ m₂.φ = m₁.φ ≫ ψ.left ∧
    (IsMonHom ψ → IsMonHom ψ') ∧
    ((∀ c, o₁.act.act c ≫ ψ = ψ ≫ o₂.act.act c) → ∀ c, o₁'.act.act c ≫ ψ' = ψ' ≫ o₂'.act.act c) ∧
    ∀ c : ℕ, Nonempty (LBIso (Hecke.lbPow o₁.P c) (o₂.P.pull (Hecke.sq2 ψ))) →
      Nonempty (LBIso (Hecke.lbPow o₁'.P c) (o₂'.P.pull (Hecke.sq2 ψ')))
def TatePull : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
  (S S' : Scheme.{0}) (s : S ⟶ Sp R) (s' : S' ⟶ Sp R) (f : S' ⟶ S) (N : ℕ) (o : GObj gb N s) (o' : GObj gb N s')
  (m : GObjMap o' o f) (k : Type) [Field k] (t : Sp k ⟶ S'),
  (∀ I : Int.Geo.TIso o (t ≫ f), ∃ I' : Int.Geo.TIso o' t, (Ind o I → Ind o' I') ∧ ∀ n x, (I'.ev n x).left ≫ m.φ = (I.ev n x).left) ∧
  ∀ I' : Int.Geo.TIso o' t, ∃ I : Int.Geo.TIso o (t ≫ f), (Ind o' I' → Ind o I) ∧ ∀ n x, (I'.ev n x).left ≫ m.φ = (I.ev n x).left
def TransPull : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S S' : Scheme.{0}) (s : S ⟶ Sp R) (s' : S' ⟶ Sp R) (f : S' ⟶ S), f ≫ s = s' → ∀ (N₁ N₂ : ℕ)
  (o₁ : GObj gb N₁ s) (o₂ : GObj gb N₂ s) (o₁' : GObj gb N₁ s') (o₂' : GObj gb N₂ s') (m₁ : GObjMap o₁' o₁ f)
  (m₂ : GObjMap o₂' o₂ f) (ψ : o₁.A ⟶ o₂.A) (h : G.GAf), IsTrans L h o₁ o₂ ψ →
  ∃ ψ' : o₁'.A ⟶ o₂'.A, IsTrans L h o₁' o₂' ψ' ∧ ψ'.left ≫ m₂.φ = m₁.φ ≫ ψ.left
def TransOfMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N : Lv p) (o o' : GObj gb N.1 s) (m : GObjMap o o' (𝟙 S)),
  ∃ θ : o.A ⟶ o'.A, θ.left = m.φ ∧ IsTrans L 1 o o' θ
def Rigid : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
  (S S' : Scheme.{0}) (s : S ⟶ Sp R) (s' : S' ⟶ Sp R) (f : S' ⟶ S), f ≫ s = s' → ∀ (N : Lv p) (o : GObj gb N.1 s)
  (o' : GObj gb N.1 s') (m m' : GObjMap o' o f), m.φ = m'.φ
def IsogFEt : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (S : Scheme.{0}) (_ : S ⟶ Sp R) (A A' : Over S) [GrpObj A]
  [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'], IsAbelianScheme A → IsAbelianScheme A' → ∀ (ψ : A ⟶ A') (ψ' : A' ⟶ A) (d : ℕ),
  0 < d → IsMonHom ψ → IsMonHom ψ' → ψ ≫ ψ' = (𝟙 A) ^ d → ψ' ≫ ψ = (𝟙 A') ^ d →
  IsFinite ψ.left ∧ Etale ψ.left ∧ Surjective ψ.left
def TransKer : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N' N : Lv p) (o : GObj gb N'.1 s) (o₁ o₂ : GObj gb N.1 s)
  (ψ₁ : o.A ⟶ o₁.A) (ψ₂ : o.A ⟶ o₂.A) (h : G.GAf), Integ L h → AdmK L N'.1 N.1 h → IsTrans L h o o₁ ψ₁ → IsTrans L h o o₂ ψ₂ →
  ∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ S),
    (∀ a : Over.mk t ⟶ o.A, a ≫ ψ₁ = 1 ↔ a ≫ ψ₂ = 1) ∧
    ∀ (a : Over.mk t ⟶ o.A) (y : D.La), a ≫ ψ₁ = toUnit _ ≫ o₁.eta y ↔ a ≫ ψ₂ = toUnit _ ≫ o₂.eta y
def QuotUniq : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A A₁ A₂ : Over (Sp k)) [GrpObj A] [IsCommMonObj A] [GrpObj A₁]
  [IsCommMonObj A₁] [GrpObj A₂] [IsCommMonObj A₂], IsAbelianScheme A → IsAbelianScheme A₁ → IsAbelianScheme A₂ →
  ∀ (ψ₁ : A ⟶ A₁) (ψ₂ : A ⟶ A₂), IsMonHom ψ₁ → IsMonHom ψ₂ → IsFinite ψ₁.left → Etale ψ₁.left → Surjective ψ₁.left →
  IsFinite ψ₂.left → Etale ψ₂.left → Surjective ψ₂.left →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Sp Ω ⟶ Sp k) (a : Over.mk t ⟶ A), a ≫ ψ₁ = 1 ↔ a ≫ ψ₂ = 1) →
  ∃ θ : A₁ ⟶ A₂, IsIso θ ∧ IsMonHom θ ∧ ψ₁ ≫ θ = ψ₂
def PolUniq : Prop := ∀ (S : Scheme.{0}) (A A' : Over S) [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'],
  IsAbelianScheme A → IsAbelianScheme A' → ∀ (ψ : A ⟶ A'), IsMonHom ψ → IsFinite ψ.left → Etale ψ.left → Surjective ψ.left →
  ∀ P Q : LB (G2 A').left, P.IsLB → Q.IsLB →
  (∃ t : (P.pull (lift (1 : A' ⟶ A') (𝟙 A')).left).Gen, t.IsGen) → (∃ t : (P.pull (lift (𝟙 A') (1 : A' ⟶ A')).left).Gen, t.IsGen) →
  (∃ t : (Q.pull (lift (1 : A' ⟶ A') (𝟙 A')).left).Gen, t.IsGen) → (∃ t : (Q.pull (lift (𝟙 A') (1 : A' ⟶ A')).left).Gen, t.IsGen) →
  LBIso (P.pull (Hecke.sq2 ψ)) (Q.pull (Hecke.sq2 ψ)) → LBIso P Q
def MapOfIso : Prop := ∀ (G₀ : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase G₀ R) (S : Scheme.{0}) (s : S ⟶ Sp R)
  (N : ℕ) (o o' : GObj gb N s) (θ : o.A ⟶ o'.A), IsIso θ → IsMonHom θ → (∀ c, o.act.act c ≫ θ = θ ≫ o'.act.act c) →
  LBIso o.P (o'.P.pull (Hecke.sq2 θ)) → (∀ y, o.eta y ≫ θ = o'.eta y) → ∃ m : GObjMap o o' (𝟙 S), m.φ = θ.left
def TransUniqPt : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (k : Type) [Field k] [IsAlgClosed k] (s : Sp k ⟶ Sp R) (N' N : Lv p) (o : GObj gb N'.1 s)
  (o₁ o₂ : GObj gb N.1 s) (ψ₁ : o.A ⟶ o₁.A) (ψ₂ : o.A ⟶ o₂.A) (h : G.GAf), Integ L h → AdmK L N'.1 N.1 h →
  IsTrans L h o o₁ ψ₁ → IsTrans L h o o₂ ψ₂ → ∃ m : GObjMap o₁ o₂ (𝟙 _), ψ₁.left ≫ m.φ = ψ₂.left
def TransDeep : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (h : G.GAf), Integ L h → ∃ k : ℕ, k.Coprime p ∧ (∀ N, AdmK L (N * k) N h) ∧ ∀ (N : Lv p) (S : Scheme.{0}) [IsLocallyNoetherian S]
  (s : S ⟶ Sp R) (o' : GObj gb (N.1 * k) s), ∃ (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ
def TransIso : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (N' N : ℕ) (o' : GObj gb N' s) (o : GObj gb N s) (ψ : o'.A ⟶ o.A),
  ∀ u ∈ L.KN 1, IsTrans L u o' o ψ → IsIso ψ
def TransOrbit : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (k : Type) [Field k] [IsAlgClosed k] (s : Sp k ⟶ Sp R) (N' N : Lv p) (o₁ o₂ : GObj gb N'.1 s)
  (o : GObj gb N.1 s) (ψ₁ : o₁.A ⟶ o.A) (ψ₂ : o₂.A ⟶ o.A), IsTrans L 1 o₁ o ψ₁ → IsTrans L 1 o₂ o ψ₂ →
  ∃ u ∈ L.KN N.1, ∃ θ : o₁.A ⟶ o₂.A, IsTrans L u o₁ o₂ θ ∧ θ ≫ ψ₂ = ψ₁
def TransFree : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (k : Type) [Field k] [IsAlgClosed k] (s : Sp k ⟶ Sp R) (N : Lv p) (o : GObj gb N.1 s),
  ∀ u ∈ L.KN 1, IsTrans L u o o (𝟙 _) → u ∈ L.KN N.1
def GenSm : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [Field R] [Algebra ℚ R] (gb : GBase D.toG R) (N : Lv p)
  (X : GenModel gb N.1), Smooth X.s ∧ IsSeparated X.s ∧ QuasiCompact X.s ∧ (D.CompactB → IsProjOver X.s)
def PowSm : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [Field R] [Algebra ℚ R] (gb : GBase D.toG R) (N : Lv p)
  (X : GenModel gb N.1) (k : ℕ), Smooth ((GlobalTheory.KS.pow X.univ.A k).hom ≫ X.s) ∧ IsSeparated ((GlobalTheory.KS.pow X.univ.A k).hom ≫ X.s) ∧
    (D.CompactB → IsProjOver ((GlobalTheory.KS.pow X.univ.A k).hom ≫ X.s))
def EtDesc : Prop := ∀ {W Z Y B : Scheme.{0}} [IsReduced W] (c : W ⟶ Z) [IsFinite c] [Etale c] [Surjective c] (pZ : Z ⟶ B)
  (pY : Y ⟶ B) [IsSeparated pY] (f : W ⟶ Y), f ≫ pY = c ≫ pZ →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x y : sp Ω ⟶ W), x ≫ c = y ≫ c → x ≫ f = y ≫ f) → Epi c ∧ ∃ g : Z ⟶ Y, c ≫ g = f
def PtEq : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (N₁ N₂ N : Lv p) (X₁ : GenModel gb N₁.1) (X₂ : GenModel gb N₂.1) (X : GenModel gb N.1) (h₁ h₂ g u : G.GAf)
  (π₁ : X₁.X ⟶ X.X) (Φ₁ : X₁.univ.A.left ⟶ X.univ.A.left) (π₂ : X₂.X ⟶ X.X) (Φ₂ : X₂.univ.A.left ⟶ X.univ.A.left),
  Wit L h₁ X₁ X π₁ Φ₁ → Wit L h₂ X₂ X π₂ Φ₂ → Integ L h₁ → Integ L h₂ → AdmK L N₁.1 N.1 h₁ → AdmK L N₂.1 N.1 h₂ →
  u ∈ L.KN N.1 → h₁ = u * (h₂ * g) → ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Sp k ⟶ Sp R) (x : Sp k ⟶ X₁.X) (y : Sp k ⟶ X₂.X),
  x ≫ X₁.s = s → y ≫ X₂.s = s → ∀ (ox : GObj gb N₁.1 s) (oy : GObj gb N₂.1 s) (mx : GObjMap ox X₁.univ x) (my : GObjMap oy X₂.univ y)
  (θ : ox.A ⟶ oy.A), IsTrans L g ox oy θ → x ≫ π₁ = y ≫ π₂ ∧ mx.φ ≫ Φ₁ = θ.left ≫ my.φ ≫ Φ₂
def PtOrbit : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (N' N : Lv p) (X' : GenModel gb N'.1) (X : GenModel gb N.1) (π : X'.X ⟶ X.X)
  (Φ : X'.univ.A.left ⟶ X.univ.A.left), Wit L 1 X' X π Φ → ∀ (k : Type) [Field k] [IsAlgClosed k] (x y : Sp k ⟶ X'.X),
  x ≫ π = y ≫ π → ∃ (ox oy : GObj gb N'.1 (x ≫ X'.s)) (mx : GObjMap ox X'.univ x) (my : GObjMap oy X'.univ y),
    y ≫ X'.s = x ≫ X'.s ∧ ∃ u ∈ L.KN N.1, ∃ θ : ox.A ⟶ oy.A, IsTrans L u ox oy θ ∧ θ.left ≫ my.φ ≫ Φ = mx.φ ≫ Φ
def WitUniq : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (N' N : Lv p) (X' : GenModel gb N'.1) (X : GenModel gb N.1) (h : G.GAf), Integ L h → AdmK L N'.1 N.1 h →
  ∀ π Φ π' Φ', Wit L h X' X π Φ → Wit L h X' X π' Φ' → π = π' ∧ Φ = Φ'
def WitComp : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (N₁ N₂ N₃ : Lv p) (X₁ : GenModel gb N₁.1) (X₂ : GenModel gb N₂.1) (X₃ : GenModel gb N₃.1) (h h' : G.GAf),
  (∀ u ∈ L.KN N₁.1, Wit L u X₁ X₁ (𝟙 _) (𝟙 _)) ∧ (Integ L h' → AdmK L N₂.1 N₃.1 h' →
  ∀ π Φ π' Φ', Wit L h X₁ X₂ π Φ → Wit L h' X₂ X₃ π' Φ' → Wit L (h' * h) X₁ X₃ (π ≫ π') (Φ ≫ Φ'))
def WitCart : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (N' N : ℕ) (X' : GenModel gb N') (X : GenModel gb N), ∀ u ∈ L.KN 1, ∀ π Φ, Wit L u X' X π Φ →
  IsPullback Φ X'.univ.A.hom X.univ.A.hom π
def WitForget : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (N M : Lv p), N.1 ∣ M.1 → ∀ (X : GenModel gb N.1) (X' : GenModel gb M.1),
  ∃ π Φ, Wit L 1 X' X π Φ ∧ IsFinite π ∧ Etale π ∧ Surjective π
def WitDeep : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (X : ∀ N : Lv p, GenModel gb N.1) (N' N : Lv p) (h : G.GAf), Integ L h →
  ∃ M : Lv p, N'.1 ∣ M.1 ∧ AdmK L M.1 N.1 h ∧ ∃ π Φ, Wit L h (X M) (X N) π Φ
def DescMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (M N' N : Lv p) (XM : GenModel gb M.1) (X' : GenModel gb N'.1) (X : GenModel gb N.1) (h : G.GAf),
  Integ L h → AdmK L N'.1 N.1 h → AdmK L M.1 N'.1 1 → ∀ c Φc π₁ Φ₁, Wit L 1 XM X' c Φc → IsFinite c → Etale c → Surjective c →
  Wit L h XM X π₁ Φ₁ → ∃ (π : X'.X ⟶ X.X) (Φ : X'.univ.A.left ⟶ X.univ.A.left), c ≫ π = π₁ ∧ Φc ≫ Φ = Φ₁ ∧
    π ≫ X.s = X'.s ∧ Φ ≫ X.univ.A.hom = X'.univ.A.hom ≫ π
def HomDesc : Prop := ∀ (S S' : Scheme.{0}) [IsReduced S'] (c : S' ⟶ S) [IsFinite c] [Etale c] [Surjective c] (A B : Over S)
  [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] (A' B' : Over S') [GrpObj A'] [IsCommMonObj A'] [GrpObj B']
  [IsCommMonObj B'], IsAbelianScheme A → IsAbelianScheme B → IsAbelianScheme B' → ∀ (a : A'.left ⟶ A.left) (b : B'.left ⟶ B.left),
  IsGrpPullback A' A c a → IsGrpPullback B' B c b → ∀ (ψ : A ⟶ B) (ψ' : A' ⟶ B'), ψ'.left ≫ b = a ≫ ψ.left → IsMonHom ψ' →
  IsMonHom ψ ∧ ∀ (χ' : B' ⟶ A') (d : ℕ), IsMonHom χ' → Surjective ψ'.left → IsFinite ψ'.left → ψ' ≫ χ' = (𝟙 A') ^ d →
    χ' ≫ ψ' = (𝟙 B') ^ d → ∃ χ : B ⟶ A, χ'.left ≫ a = b ≫ χ.left ∧ ψ ≫ χ = (𝟙 A) ^ d ∧ χ ≫ ψ = (𝟙 B) ^ d
def PolDesc : Prop := ∀ (G₀ : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase G₀ R) (S S' : Scheme.{0}) (s : S ⟶ Sp R)
  (s' : S' ⟶ Sp R) (c : S' ⟶ S) [IsFinite c] [Etale c] [Surjective c] (N₁ N₂ : ℕ) (o₁ : GObj gb N₁ s) (o₂ : GObj gb N₂ s)
  (o₁' : GObj gb N₁ s') (o₂' : GObj gb N₂ s') (m₁ : GObjMap o₁' o₁ c) (m₂ : GObjMap o₂' o₂ c) (ψ : o₁.A ⟶ o₂.A)
  (ψ' : o₁'.A ⟶ o₂'.A), IsMonHom ψ → ψ'.left ≫ m₂.φ = m₁.φ ≫ ψ.left → ∀ e : ℕ,
  Nonempty (LBIso (Hecke.lbPow o₁'.P e) (o₂'.P.pull (Hecke.sq2 ψ'))) → Nonempty (LBIso (Hecke.lbPow o₁.P e) (o₂.P.pull (Hecke.sq2 ψ)))
def TransDesc : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S S' : Scheme.{0}) [IsReduced S'] (s : S ⟶ Sp R) (s' : S' ⟶ Sp R) (c : S' ⟶ S) [IsFinite c] [Etale c]
  [Surjective c], c ≫ s = s' → ∀ (N₁ N₂ : ℕ) (o₁ : GObj gb N₁ s) (o₂ : GObj gb N₂ s) (o₁' : GObj gb N₁ s') (o₂' : GObj gb N₂ s')
  (m₁ : GObjMap o₁' o₁ c) (m₂ : GObjMap o₂' o₂ c) (ψ : o₁.A ⟶ o₂.A) (ψ' : o₁'.A ⟶ o₂'.A) (h : G.GAf),
  ψ'.left ≫ m₂.φ = m₁.φ ≫ ψ.left → IsTrans L h o₁' o₂' ψ' → IsTrans L h o₁ o₂ ψ
def TransCancel : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R]
  (gb : GBase D.toG R) (S : Scheme.{0}) (s : S ⟶ Sp R) (M N' N : Lv p) (o : GObj gb M.1 s) (o₁ : GObj gb N'.1 s)
  (o₂ : GObj gb N.1 s) (θ : o.A ⟶ o₁.A) (χ : o₁.A ⟶ o₂.A) (h : G.GAf), Integ L h → AdmK L M.1 N.1 h → IsTrans L 1 o o₁ θ →
  IsTrans L h o o₂ (θ ≫ χ) → IsTrans L h o₁ o₂ χ
def WitEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (X : ∀ N : Lv p, GenModel gb N.1) (N' N : Lv p) (h : G.GAf), Integ L h → AdmK L N'.1 N.1 h →
  ∃ π Φ, Wit L h (X N') (X N) π Φ
def WitOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (X : ∀ N : Lv p, GenModel gb N.1) (N' N : Lv p), AdmK L N'.1 N.1 1 →
  ∀ π Φ, Wit L 1 (X N') (X N) π Φ → IsFinite π ∧ Etale π ∧ Surjective π
def WitTrans : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (X : ∀ N : Lv p, GenModel gb N.1) (N' N : Lv p), ∀ π Φ, Wit L 1 (X N') (X N) π Φ →
  ∀ (k : Type) [Field k] [IsAlgClosed k] (x y : Sp k ⟶ (X N').X), x ≫ π = y ≫ π →
  ∃ u ∈ L.KN N.1, ∀ π' Φ', Wit L u (X N') (X N') π' Φ' → x ≫ π' = y ∧
    ∀ a : Sp k ⟶ (X N').univ.A.left, a ≫ (X N').univ.A.hom = x → a ≫ Φ' ≫ Φ = a ≫ Φ
def WitFree : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (X : ∀ N : Lv p, GenModel gb N.1) (N' N : Lv p), L.KN N'.1 ≤ L.KN N.1 → ∀ u ∈ L.KN N.1, ∀ π Φ,
  Wit L u (X N') (X N') π Φ → ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ (X N').X), x ≫ π = x → u ∈ L.KN N'.1
def TwFEt : Prop := ∀ {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) (i j : X.ι) (a : X.admitted i j 1),
  FEt (X.tr i j 1 a.1 a.2) ((X.K i).relIndex (X.K j))
def SigmaFEt : Prop := ∀ {Y Z : Scheme.{0}} (s : Y ⟶ Z) (d : ℕ) (I : Type) [Finite I], FEt s d →
  FEt (Sigma.desc fun _ : I => s) (Nat.card I * d)
def TwMem : Prop := ∀ {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {F : Type} [Field F] (T : Th.{u} B F)
  (m i j : X.ι) (a : X.admitted i j 1), X.K m ≤ X.K i → (∀ k ∈ X.K j, ∀ u ∈ X.K m, k * u * k⁻¹ ∈ X.K m) →
  ∀ (I A : Type) [Fintype I] [Fintype A] (e : I → G) (he : ∀ c, X.admitted i j (e c)) (r : A → G), (∀ x, r x ∈ X.K j) →
  (∀ k ∈ X.K j, ∃! x, k * (r x)⁻¹ ∈ X.K i) →
  ∀ (ht : (Sigma.desc fun c : I => X.tr i j (e c) (he c).1 (he c).2) ≫ X.q j = (Sigma.desc fun _ : I => X.tr i j 1 a.1 a.2) ≫ X.q j) tr,
  T.IsTr (X.q j) _ (Sigma.desc fun _ : I => X.tr i j 1 a.1 a.2) tr →
  ∀ x, X.pl T m j 1 (tr (T.pull _ ht x)) = ∑ c, ∑ y, X.pl T m j (e c * r y) x
def SumFn : Prop := ∀ {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {F : Type} [Field F] (T : Th.{u} B F)
  (m j : X.ι) (A : Type) [Fintype A] (e : A → G), (∀ a, X.admitted m j (e a)) → ∀ f : G → F,
  (∀ y, f y = (Nat.card {a : A // e a * y ∈ X.K j} : ℕ)) → (∀ g, f g ≠ 0 → X.admitted m j g⁻¹) ∧
    ((∀ k ∈ X.K j, ∀ g, f (k * g) = f g) → X.IsFn j f) ∧
    ∀ x, ∑ a, X.pl T m j (e a) x = ∑ᶠ y : G ⧸ X.K j, f y.out • X.pl T m j y.out⁻¹ x
def MemOp : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [Field R] [Algebra ℚ R]
  (gb : GBase D.toG R) (k : ℕ) (T : KS L gb k) (N : Lv p) (J : Type) (g : J → Mem L N) (j : J) (F : Type) [Field F] [CharZero F]
  (Θ : Th.{u} (Sp R) F), Θ.Good → ∀ f : G.GAf → F,
  (∀ y, f y = (Nat.card {k : (g j).K ⧸ (L.KN (g j).M.1).subgroupOf (g j).K // (g j).h * (k.out : G.GAf) * y ∈ L.KN N.1} : ℕ)) →
  T.X.IsFn (T.lev N) f ∧ ∀ tr, Θ.IsTr (T.tower N g).q ((T.tower N g).s j ≫ (T.tower N g).q) ((T.tower N g).s j) tr →
    tr ∘ₗ Θ.pull ((T.tower N g).t j) ((T.tower N g).comm j) = T.X.hecke Θ (T.lev N) f
end UpperTheory.Gal.G3
end


