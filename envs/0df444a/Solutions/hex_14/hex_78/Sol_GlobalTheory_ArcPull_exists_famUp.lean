-- Prove2me | solution 1 for GlobalTheory.ArcPull.exists_famUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:50:57.069728+00:00
-- url     : https://prove2.me/submissions/2daa2500-4fa1-4cf3-bd01-6780adccf81e

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_8a.hex_ad.Thm_GlobalTheory_ArcPull_exists_secUp
import Theorems.hex_5e.hex_49.Thm_GlobalTheory_ArcPull_secRel_up
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_ArcPull_cPoint_proj
import Theorems.hex_45.hex_de.Thm_GlobalTheory_ArcPull_psi_val
import Theorems.hex_23.hex_8a.Thm_GlobalTheory_ArcPull_rig_val
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_ArcPull_tau_val
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_ArcTransport_psi_val
import Theorems.hex_c4.hex_75.Thm_GlobalTheory_ArcTransport_rig_val
import Theorems.hex_55.hex_5e.Thm_GlobalTheory_ArcTransport_tau_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_ba.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_famMult
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {hD} {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
namespace GlobalTheory.ArcPull
theorem _root_.solution (hF : Compat φ F) {k : ℕ} (s' : Fam D' F k) :
    ∃ s : Fam D F k, ∀ α β, hD.xe α = β → SecUp hD κ (s'.s α) (s.s β) := by
  choose s hs using fun β => exists_secUp hκ (hD.xe.apply_symm_apply β) (s'.s (hD.xe.symm β))
  have hs' : ∀ α β, hD.xe α = β → SecUp hD κ (s'.s α) (s β) := fun α β e => by
    obtain rfl : hD.xe.symm β = α := by rw [← e, AddEquiv.symm_apply_apply]
    exact hs β
  refine ⟨⟨s, fun mu β => ?_⟩, hs'⟩
  obtain ⟨mu, rfl⟩ := hD.xe.surjective mu
  obtain ⟨α, rfl⟩ := hD.xe.surjective β
  have e₁ : hD.xe (α + k • mu) = hD.xe α + k • hD.xe mu := by rw [map_add, map_nsmul]
  refine secRel_up hκ hF rfl e₁ ((cPoint_proj hD (T := TF (R := R) F) (T' := TF (R := R') F) (𝟙 _)
    (hF.base.trans (Category.id_comp _).symm) mu).trans (Category.id_comp _)) (trF_eq D' F mu) (trF_eq D F _)
    (hs' _ _ rfl) (hs' _ _ e₁) (fun y J J' hJ hJ' => ?_) (s'.fe mu α)
  have sq : (𝟙 (Sp F) ≫ jFK (R := R') F) ≫ jK R' ≫ spMap φ = (𝟙 (Sp F) ≫ jFK (R := R) F) ≫ jK R := by
    rw [Category.id_comp, Category.id_comp]; exact hF.sq
  have a₁ : ∀ χ, (𝟙 (Sp F) ≫ jFK (R := R') F) ≫ D'.xK χ = (cP D' (TF (R := R') F) χ).left := fun χ =>
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  have a₂ : (𝟙 (Sp F) ≫ jFK (R := R') F) ≫ (1 : TK R' ⟶ D'.P.A).left = (1 : TF (R := R') F ⟶ D'.P.A).left :=
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  have b₁ := tau_val hD _ _ sq hJ hJ' mu α
  have b₂ := psi_val hD _ _ sq hJ hJ' mu
  have b₃ := rig_val hD _ _ sq hJ hJ'
  rw [a₁, a₁, a₁, a₂, cPoint_add, mul_comm (cP D' _ mu)] at b₁
  rw [a₁] at b₂
  rw [a₂] at b₃
  have c : vS (DegPre.famMult D F k (hD.xe mu) (hD.xe α)) y J =
      val (D.tau (hD.xe mu) (hD.xe α)) (𝟙 (Sp F) ≫ jFK (R := R) F) y J *
      (val (D.psi (hD.xe mu)) (𝟙 (Sp F) ≫ jFK (R := R) F) y J ^ k * val D.rigK (𝟙 (Sp F) ≫ jFK (R := R) F) y J ^ k) :=
    (val_famMult (𝟙 (TF (R := R) F)) hJ k _ _).trans (congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) (map_pow _ _ _) (map_pow _ _ _)))
  have c' : vS (DegPre.famMult D' F k mu α) y J' = val (D'.tau mu α) (𝟙 (Sp F) ≫ jFK (R := R') F) y J' *
      (val (D'.psi mu) (𝟙 (Sp F) ≫ jFK (R := R') F) y J' ^ k * val D'.rigK (𝟙 (Sp F) ≫ jFK (R := R') F) y J' ^ k) :=
    (val_famMult (𝟙 (TF (R := R') F)) hJ' k _ _).trans (congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) (map_pow _ _ _) (map_pow _ _ _)))
  rw [c, c', b₁, b₂, b₃]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  module
end GlobalTheory.ArcPull
