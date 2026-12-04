-- Prove2me | solution 1 for GlobalTheory.NormDescent.ratio_defects
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:34:27.511008+00:00
-- url     : https://prove2.me/submissions/da76bc05-f59e-4706-a259-d285a1526bb0

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_97.hex_bd.Thm_GlobalTheory_NormDescent_even_defect
import Theorems.hex_77.hex_8a.Thm_GlobalTheory_NormDescent_tau_defect
import Theorems.hex_71.hex_34.Thm_GlobalTheory_NormDescent_bimult_defect
import Theorems.hex_ca.hex_59.Thm_GlobalTheory_NormDescent_val_tau_ratio
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5d.hex_8f.Thm_GlobalTheory_FieldPull_unitAt_genMap
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_28.hex_78.Thm_GlobalTheory_TauTwist_unitAt_injective
import Theorems.hex_83.hex_4c.Thm_GlobalTheory_TauTwist_unitAt_kappa
import Theorems.hex_eb.hex_91.Thm_GlobalTheory_TauTwist_val_tau_add
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
variable {k K : Type} [Field k] [Field K] (β : k →+* K) (D : DegPre K) (ψ : PsiFam D) (hψ : ∀ χ, (ψ χ).IsGen)
  (u : D.X → (FractionRing K)ˣ) (hu : ∀ χ (z : (TK K).left) J, Good D.P.L z J → val (D.psi χ) (𝟙 _) z J =
      unitAt (A := FractionRing K) (Z := (TK K).left) (𝟙 _) z (u χ) * val (ψ χ) (𝟙 _) z J)
include hu
namespace GlobalTheory.NormDescent
theorem _root_.solution (hG : GlobalFnsSt) (D₀ : DegPre k) (h : IsPullDeg β D₀ (withPsi D ψ hψ)) (hE : D.PsiEven)
    (hB : D.TauBimult) {n : ℕ} (hc : ∀ y, D.c y ^ n = 1) (hκ : ∀ y y', kappa hc y y' = 1)
    (hc₀ : ∀ y, D₀.c y ^ n = 1) :
    (∀ x, ∃ r, u (-x) * (u x)⁻¹ = Units.map (fracMap β.injective).toMonoidHom r) ∧
    (∀ a a' b, ∃ r, polar u (a + a') b * (polar u a b * polar u a' b)⁻¹ = Units.map (fracMap β.injective).toMonoidHom r) ∧
    ∀ a b, ∃ r, polar u (n • a) (n • b) = Units.map (fracMap β.injective).toMonoidHom r := by
  let z : (TK K).left := IsLocalRing.closedPoint (FractionRing K)
  obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB (Z := (TK K).left) z
  let υ := unitAt (A := FractionRing K) (Z := (TK K).left) (𝟙 _) z
  have inj : Function.Injective υ := unitAt_injective z
  refine ⟨fun x => ?_, fun a a' b => ?_, fun a b => ?_⟩
  · obtain ⟨r, hr⟩ := even_defect hG β.injective h x
    have e₁ : val (ψ (-x)) (𝟙 _) z J * val D.sym (𝟙 _ ≫ D.xK x) z J =
      υ (Units.map (fracMap β.injective).toMonoidHom r) * val (ψ x) (𝟙 _) z J :=
      (hr z J hJ).trans (congrArg₂ (· * ·) (FieldPull.unitAt_genMap β z r) rfl)
    have e₂ : υ (u (-x)) * val (ψ (-x)) (𝟙 _) z J * val D.sym (𝟙 _ ≫ D.xK x) z J = υ (u x) * val (ψ x) (𝟙 _) z J :=
      (congrArg₂ (· * ·) (hu _ z J hJ) (val_pull hJ _ _ _)).symm.trans ((val_mul hJ _ _ _).symm.trans
        ((val_corr hJ (hE x) (𝟙 _)).trans (hu _ z J hJ)))
    refine ⟨r⁻¹, inj ?_⟩
    rw [map_inv, map_inv, map_mul, map_inv]
    apply Additive.ofMul.injective
    have e₁' := congrArg Additive.ofMul e₁
    have e₂' := congrArg Additive.ofMul e₂
    simp only [ofMul_mul, ofMul_inv] at e₁' e₂' ⊢
    linear_combination (norm := abel) e₂' - e₁'
  · obtain ⟨r, hr⟩ := bimult_defect hG β.injective h a a' b
    let τ := fun a b => val ((withPsi D ψ hψ).tau a b) (𝟙 _) z J
    let θ := th D (T := TK K) z J (cP D _ a) (cP D _ a') (cP D _ b)
    have e₁ : τ (a + a') b * θ = υ (Units.map (fracMap β.injective).toMonoidHom r) * (τ a b * τ a' b) :=
      (hr z J hJ).trans (congrArg₂ (· * ·) (FieldPull.unitAt_genMap β z r) rfl)
    have e₂ : υ (polar u (a + a') b) * τ (a + a') b * θ = (υ (polar u a b) * τ a b) * (υ (polar u a' b) * τ a' b) :=
      (congrArg₂ (· * ·) (val_tau_ratio D ψ hψ u hu _ _ hJ) rfl).symm.trans
        ((val_tau_add (𝟙 (TK K)) hJ hB a a' b).trans
          (congrArg₂ (· * ·) (val_tau_ratio D ψ hψ u hu _ _ hJ) (val_tau_ratio D ψ hψ u hu _ _ hJ)))
    refine ⟨r⁻¹, inj ?_⟩
    rw [map_inv, map_inv, map_mul, map_inv, map_mul]
    apply Additive.ofMul.injective
    have e₁' := congrArg Additive.ofMul e₁
    have e₂' := congrArg Additive.ofMul e₂
    simp only [ofMul_mul, ofMul_inv] at e₁' e₂' ⊢
    linear_combination (norm := abel) e₂' - e₁'
  · obtain ⟨r, hr⟩ := tau_defect β.injective h (n • a) (n • b) (cPoint_nsmul_eq_one hc _ a) (cPoint_nsmul_eq_one hc _ b)
      (by rw [map_nsmul]; exact cPoint_nsmul_eq_one hc₀ _ _) (by rw [map_nsmul]; exact cPoint_nsmul_eq_one hc₀ _ _)
    have e := (unitAt_kappa hc a b hJ).trans ((val_tau_ratio D ψ hψ u hu _ _ hJ).trans
      (congrArg₂ (· * ·) rfl ((hr z J hJ).trans (FieldPull.unitAt_genMap β z r))))
    rw [hκ] at e
    refine ⟨r⁻¹, inj ?_⟩
    rw [map_inv, map_inv, eq_inv_iff_mul_eq_one]
    exact e.symm.trans (map_one _)
end GlobalTheory.NormDescent
