-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.exists_cmLat_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:06:07.086684+00:00
-- url     : https://prove2.me/submissions/ecab1ffa-49b4-49b2-b15c-bd9d5aee4d21

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_CM_LatModel_exists_sum
import Theorems.hex_08.hex_60.Thm_GlobalTheory_CM_CMLat_f_injective
import Theorems.hex_4b.hex_85.Thm_GlobalTheory_CM_exists_type_period
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.LatModel
theorem _root_.solution (D₀ : Datum H) (hp : D₀.p = 1) (hq : D₀.q = 0) :
    ∃ (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe)
      (Z : CMLat hP 1 1), D.p = 1 ∧ D.q = 1 ∧ IsTypeFn H 1 1 ty ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
  obtain ⟨g₁, t₁, P₁, y₁, h₁⟩ := exists_type_period D₀
  obtain ⟨g₂, t₂, P₂, y₂, h₂⟩ := exists_type_period (oppDatum D₀)
  obtain ⟨D, e, P, a, b, hE, hy, hP, hv⟩ := exists_sum D₀ (oppDatum D₀) h₁ h₂ y₁ y₂
  simp only [oppDatum_p, oppDatum_q, hp, hq] at a b y₁ y₂
  let f₁ : D₀.La →ₗ[𝓞 E] D.La := e.symm.toLinearMap ∘ₗ LinearMap.inl _ _ _
  let f₂ : (oppDatum D₀).La →ₗ[𝓞 E] D.La := e.symm.toLinearMap ∘ₗ LinearMap.inr _ _ _
  have k₁ : ∀ x, e (f₁ x) = (x, 0) := fun x => by simp [f₁]
  have k₂ : ∀ x, e (f₂ x) = (0, x) := fun x => by simp [f₂]
  have u₁ : ∀ x, f₁ x ∈ PureType.lat hP H.rt0 := fun x i => Fin.addCases (fun i hi => by
    have : P₁ x i = 0 := (CMLat.ofPositive hp hq h₁ y₁).pure (.inl 0) x i (by simpa using hi)
    rw [hv, k₁]; simpa using this) (fun i _ => by rw [hv, k₁]; simp) i
  have u₂ : ∀ x, f₂ x ∈ PureType.lat hP (-H.rt0) := fun x i => Fin.addCases (fun i _ => by rw [hv, k₂]; simp)
    (fun i hi => by
      have : P₂ x i = 0 := (CMLat.ofNegative (D := oppDatum D₀) hq hp h₂ y₂).pure (.inr 0) x i (by simpa using hi)
      rw [hv, k₂]; simpa using this) i
  have v₁ : ∀ x y, D.EF (f₁ x) (f₁ y) = D₀.EF ((1 : 𝓞 E) • x) y := fun x y => by rw [hE, k₁, k₁]; simp
  have v₂ : ∀ x y, D.EF (f₂ x) (f₂ y) = (oppDatum D₀).EF ((1 : 𝓞 E) • x) y := fun x y => by rw [hE, k₂, k₂]; simp
  have w : ∀ x, x = f₁ (e x).1 + f₂ (e x).2 := fun x => e.injective (by rw [map_add, k₁, k₂]; simp)
  let Z : CMLat hP 1 1 :=
    { D₁ := fun b => match b with
        | true => D₀
        | false => oppDatum D₀
      sigP := ⟨hp, hq⟩
      sigM := ⟨hq, hp⟩
      f := fun j => match j with
        | .inl _ => f₁
        | .inr _ => f₂
      pure := fun j x => match j, x with
        | .inl _, x => u₁ x
        | .inr _, x => u₂ x
      hh := fun _ => 1
      form := fun j x y => match j, x, y with
        | .inl _, x, y => v₁ x y
        | .inr _, x, y => v₂ x y
      span := ⟨1, one_pos, fun x => ⟨fun j => match j with
        | .inl _ => (e x).1
        | .inr _ => (e x).2, by
          rw [one_smul, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
          exact w x⟩⟩ }
  exact ⟨D, _, _, P, hP, Z, a, b, by rw [a, b] at hy; exact hy,
    fun j => ⟨Z.f_injective (by rw [a, b]) j, rfl⟩⟩
end GlobalTheory.CM.LatModel
