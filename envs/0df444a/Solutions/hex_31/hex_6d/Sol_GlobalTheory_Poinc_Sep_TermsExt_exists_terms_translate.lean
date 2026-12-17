-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.TermsExt.exists_terms_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:37:51.066945+00:00
-- url     : https://prove2.me/submissions/a1dee8ec-5746-4c6e-8251-4836c3f70f1f

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConstMul
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusTorsionPointOfLabelOrthogonalStatement
import Definitions.hex_b2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberTorsionPointsAdditiveLabelStatement
import Definitions.hex_a1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidificationMatchingFramesTorsionFramesStatement
import Definitions.hex_6f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTranslateLiesOverProductTorsionFraStatement
import Definitions.hex_c7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTermsTorusTranslate
import Theorems.hex_28.hex_a3.Thm_GlobalTheory_Poinc_Sep_TermsExt_exists_frAt_ratio
import Theorems.hex_11.hex_ff.Thm_GlobalTheory_Poinc_Sep_TermsExt_over_scale
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_f3.hex_76.Thm_GlobalTheory_Ex_FamVal_exists_pt
import Theorems.hex_99.hex_2c.Thm_GlobalTheory_Ex_GtValues_exists_pt
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_GeneratorLaw_exists_pt
import Theorems.hex_c8.hex_42.Thm_GlobalTheory_HolGen_exists_pt
import Theorems.hex_c0.hex_1e.Thm_GlobalTheory_IsBig_of_pow
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_69.hex_40.Thm_GlobalTheory_KnownTwist_exists_pt
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_LineFinite_exists_pt
import Theorems.hex_af.hex_69.Thm_GlobalTheory_PeriodBalance_cst_eq
import Theorems.hex_90.hex_9d.Thm_GlobalTheory_Poinc_DivDeep_torsFrame_two_levels
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_PrimSec_cst_eq
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_36.hex_30.Thm_GlobalTheory_SS_StrictLaw_exists_pt
import Theorems.hex_a0.hex_db.Thm_GlobalTheory_SaturatedSections_cst_eq
import Theorems.hex_74.hex_7d.Thm_GlobalTheory_SectionKernel_cst_eq
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_34.hex_61.Thm_GlobalTheory_T_exists_rigidification_matchingFrames_torsionFrames
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_T_exists_torusTorsionPoint_of_label_orthogonal
import Theorems.hex_e9.hex_fe.Thm_GlobalTheory_T_memberTorsionPoints_additive_label
import Theorems.hex_64.hex_5f.Thm_GlobalTheory_T_torusExtension_translate_liesOver_product_torsionFrame
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_59.hex_c5.Thm_GlobalTheory_TorusExt_isZero_iff_eq
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_TorusNil_exists_pt
import Theorems.hex_0d.hex_f5.Thm_GlobalTheory_UT_CoefBasic_cstH_inj
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6c.hex_fa.Thm_GlobalTheory_UT_ThetaAverage_coef_translate
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_UT_ThetaAverage_val_translate
import Theorems.hex_dc.hex_ca.Thm_GlobalTheory_UT_TorsionValue_exists_frm_scale
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_a8.hex_2c.Thm_GlobalTheory_ZH_ClassWeight_exists_qkPt_tor
import Theorems.hex_ed.hex_ca.Thm_GlobalTheory_ZH_CrdIso_exists_pt
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b2.hex_58.Thm_GlobalTheory_ZH_PowSec_exists_pt
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_83.hex_16.Thm_GlobalTheory_ZH_SecCoord_exists_pt
import Theorems.hex_01.hex_0e.Thm_GlobalTheory_ZH_TestMap_exists_pt
import Theorems.hex_b4.hex_6a.Thm_GlobalTheory_ZH_TorusPerp_exists_qkPt_tor
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_00.hex_9f.Thm_P2M_GlobalTheory_FamSpan_exists_good__4ec0b6819754
import Theorems.hex_93.hex_f0.Thm_P2M_GlobalTheory_RigidLinearisation_exists_good__42b2c5dc4024
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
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
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.TermsExt
open GlobalTheory.UT.CoefBasic GlobalTheory.UT.TorsionValue
attribute [local instance] GlobalTheory.TorusExt.gtGroup
namespace GlobalTheory.Poinc.Sep.TermsExt
theorem _root_.solution : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ) (Z : Scheme.{0}) (i : F.X ⟶ Z) (X₁ : Setup F W i) (z₁ : X₁.M.Z) (act : Matrix (Fin 8) (Fin 8) ℤ → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)) (x₀ : X₁.S.Gam), X₁.M.Div X₁.S.th x₀ z₁ → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (X : Type) [AddCommGroup X] (m : ℕ) (t : Fin m → V) (δ : Fin m → LinearMap.BilinForm ℤ X) (𝔪 : UMem X₁ z₁ act V ev X t δ), ∀ (C : Type) (lab : C → X₁.S.Gam), (∀ c, lab c ∈ X₁.S.HH X₁.M z₁) → ∀ T : (Fin 8 → X) → C → V, 𝔪.Terms x₀ lab T → ∀ (c : C), ∀ τ ∈ X₁.S.TT X₁.M z₁, ∃ T' : (Fin 8 → X) → Unit → V, 𝔪.Terms x₀ (fun _ : Unit => lab c + τ) T' := by
  intro g n F W Z i X₁ z₁ act x₀ _ V _ _ _ ev X _ m t δ 𝔪 C lab _ T hT c τ hτ
  obtain ⟨x, fr, th, w₀, s, g', w, hx, hfr, hth, hw₀, hexp, hg', hTc⟩ := hT
  obtain ⟨χ, hχ1, hχ⟩ := GlobalTheory.T.exists_torusTorsionPoint_of_label_orthogonal g n F W Z i X₁ z₁ act V ev X m t δ 𝔪 τ hτ
  obtain ⟨p₀, hp₀y, hg₀⟩ := GlobalTheory.ZH.TorusPerp.exists_qkPt_tor 𝔪.D.3 χ hχ1
  obtain ⟨p, xτ, hpy, hpg, hpq, hxτ⟩ := hχ p₀.g hg₀
  have hxadd := GlobalTheory.T.memberTorsionPoints_additive_label g n F W Z i X₁ z₁ act V ev X m t δ 𝔪 x hx (lab c) τ xτ hxτ
  obtain ⟨ρA, hρA, hρfr⟩ := GlobalTheory.T.exists_rigidification_matchingFrames_torsionFrames g n F W Z i X₁ z₁ act V ev X m t δ 𝔪 x fr hx hfr
  obtain ⟨hg'o, hwc, hover⟩ := hg' c
  have hadd : (g' c).IsAdd p₀.g (g' c + p₀.g) := (GlobalTheory.TorusExt.isAdd_iff_eq _ _ _).mpr rfl
  obtain ⟨hb, -⟩ := GlobalTheory.UT.ThetaAverage.val_translate hg₀ hadd
  obtain ⟨w₂, hw₂gen, hw₂⟩ : ∃ w₂ : Frm 𝔪.D.toPre (FractionRing V) 1 (g' c + p₀.g).b, w₂.IsGen ∧
      ∀ z J, Good 𝔪.D.toPre.P.L z J → val w₂ (𝟙 _) z J = val (w c) (𝟙 _) z J := by
    generalize (g' c + p₀.g).b = b at hb ⊢
    subst hb
    exact ⟨w c, hwc, fun _ _ _ => rfl⟩
  obtain ⟨e₂, he₂t, he₂o⟩ := GlobalTheory.T.torusExtension_translate_liesOver_product_torsionFrame g n F W Z i X₁ z₁ act V ev X m t δ 𝔪 w₀ hw₀ ρA hρA (x (lab c)) (fr (lab c))
    (hρfr _) (g' c) (w c) hg'o hwc hover χ hχ1 p₀.g hg₀ p xτ hpy hpg hpq (g' c + p₀.g) hadd w₂ hw₂ (x (lab c + τ)) hxadd
  obtain ⟨κ, hκ0, hκ⟩ := exists_frAt_ratio he₂t.2.1 (hfr (lab c + τ)).1
  obtain ⟨w', hw'gen, hw'⟩ := GlobalTheory.UT.TorsionValue.exists_frm_scale w₂ hw₂gen (inv_ne_zero hκ0)
  have hover' := over_scale 𝔪 hw₂gen hκ0 hκ hw' he₂o
  have hrN : 0 < X₁.S.r * X₁.S.N := by
    obtain ⟨j, -, hj⟩ := X₁.ρ.r_eq
    rw [hj, X₁.ρ.N_eq]
    have := X₁.ρ.n_prime.pos
    positivity
  have hκpow : κ ^ ((X₁.S.r * X₁.S.N) ^ 2 * (X₁.S.r * X₁.S.N) ^ 2) = 1 := by
    obtain ⟨z₀⟩ := exists_pt (R := V) (F := FractionRing V)
    obtain ⟨J₀, hJ₀⟩ := exists_good' 𝔪.A.isLB (z₀ : (TFK (R := V) (FractionRing V)).left)
    have h := GlobalTheory.Poinc.DivDeep.torsFrame_two_levels 𝔪.A (hρfr (lab c + τ)) he₂t hJ₀
    rw [div_self', one_pow] at h
    have hk := hκ z₀ J₀ hJ₀
    apply cstH_inj (R := V) z₀
    rw [map_pow, map_one]
    have hq : (val (fr (lab c + τ)) (𝟙 _) z₀ J₀ / val e₂ (𝟙 _) z₀ J₀).val = cstH (R := V) z₀ κ := by
      rw [div_eq_mul_inv, Units.val_mul, hk, _root_.mul_assoc, Units.mul_inv, _root_.mul_one]
      rfl
    rw [← hq, ← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hint : ∀ mu : Fin 8 → X, ∃ y : V,
      algebraMap V (FractionRing V) y = κ⁻¹ * (χ (Multiplicative.ofAdd (𝔪.e₈ mu))).val := by
    intro mu
    have hcl : IsIntegrallyClosed V := 𝔪.cn.2.1
    have h1 : (χ (Multiplicative.ofAdd (𝔪.e₈ mu))) ^ (X₁.S.r * X₁.S.N) = 1 := by
      rw [← MonoidHom.pow_apply, hχ1, MonoidHom.one_apply]
    have hpow : (κ⁻¹ * (χ (Multiplicative.ofAdd (𝔪.e₈ mu))).val) ^
        ((X₁.S.r * X₁.S.N) ^ 2 * (X₁.S.r * X₁.S.N) ^ 2 * (X₁.S.r * X₁.S.N)) = 1 := by
      rw [mul_pow, inv_pow, pow_mul, hκpow, one_pow, inv_one, _root_.one_mul, ← Units.val_pow_eq_pow_val, pow_mul', h1,
        one_pow, Units.val_one]
    have hI : IsIntegral V (κ⁻¹ * (χ (Multiplicative.ofAdd (𝔪.e₈ mu))).val) := by
      refine IsIntegral.of_pow (Nat.mul_pos (Nat.mul_pos (pow_pos hrN 2) (pow_pos hrN 2)) hrN) ?_
      rw [hpow]
      exact isIntegral_one
    exact IsIntegrallyClosed.isIntegral_iff.mp hI
  choose y hy using hint
  have hcoef : ∀ mu, coef s (g' c + p₀.g) w' (𝔪.e₈ mu) =
      κ⁻¹ * (χ (Multiplicative.ofAdd (𝔪.e₈ mu))).val * coef s (g' c) (w c) (𝔪.e₈ mu) := by
    intro mu
    refine GlobalTheory.UT.ThetaAverage.coef_translate hg₀ hadd hwc (fun z J hJ => ?_) s (𝔪.e₈ mu)
    rw [hw' z J hJ, hw₂ z J hJ, cst_eq]
  have hg₂o : ∃ o, GtPtF.IsNsmul (X₁.S.r * X₁.S.N) (g' c + p₀.g) o ∧ o.IsZero := by
    obtain ⟨o, ho, hoz⟩ := hg'o
    rw [GlobalTheory.TorusExt.isNsmul_iff_eq] at ho
    rw [GlobalTheory.TorusExt.isZero_iff_eq] at hoz
    refine ⟨0, (GlobalTheory.TorusExt.isNsmul_iff_eq _ _ _).mpr ?_, (GlobalTheory.TorusExt.isZero_iff_eq _).mpr rfl⟩
    rw [smul_add, ← ho, hoz, zero_add, GlobalTheory.TorusExt.qk_nsmul 𝔪.D.3 p₀, hp₀y, map_zero]
  refine ⟨fun mu _ => y mu * T mu c, x, fr, th, w₀, s, fun _ => g' c + p₀.g, fun _ => w', hx, hfr, hth, hw₀, hexp,
    fun _ => ⟨hg₂o, hw'gen, hover'⟩, fun mu _ => ?_⟩
  rw [map_mul, hy mu, hcoef mu, ← hTc mu c]
  ring
end GlobalTheory.Poinc.Sep.TermsExt
