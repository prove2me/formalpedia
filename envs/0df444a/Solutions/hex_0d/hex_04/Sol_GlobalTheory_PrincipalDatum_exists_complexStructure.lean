-- Prove2me | solution 1 for GlobalTheory.PrincipalDatum.exists_complexStructure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:55.885331+00:00
-- url     : https://prove2.me/submissions/846c4830-0369-462e-a410-89461643be30

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Theorems.hex_8b.hex_a5.Thm_P2M_GlobalTheory_PrincipalDatum_coe_mul__1fb7937f46d1
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_PrincipalDatum_act_act
import Theorems.hex_9e.hex_a6.Thm_GlobalTheory_PrincipalDatum_act_natCast
import Theorems.hex_e7.hex_88.Thm_GlobalTheory_PrincipalDatum_act_neg
import Theorems.hex_4c.hex_3b.Thm_GlobalTheory_PrincipalDatum_eq_act
import Theorems.hex_ae.hex_ea.Thm_GlobalTheory_PrincipalDatum_trace_act
import Theorems.hex_bb.hex_76.Thm_GlobalTheory_PrincipalDatum_principal_root_re_zero_im_sq
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_de.hex_a4.Thm_GlobalTheory_HostModel_trForm_baseChange_pos
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrincipalDatum
open GlobalTheory.HostModel
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
namespace GlobalTheory.PrincipalDatum
theorem _root_.solution (H : Host E) {M : Type} [AddCommGroup M] [Module (𝓞 E) M]
    (ψ : M →ₗ[𝓞 E] 𝓞 E) (hψ : Function.Injective ψ) (hr : Module.finrank ℤ M = Module.finrank ℤ (𝓞 E))
    (EF : LinearMap.BilinForm ℤ M) (adj : ∀ (a : 𝓞 E) x y, EF (a • x) y = EF x (H.bar a • y))
    (c : ℤ) (hc : 0 < (c : ℝ) * H.rt0.im) (hEF : ∀ x y, c * EF (H.rt • x) y = trForm H (ψ x) (ψ y)) :
    ∃ J : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ ⊗[ℤ] M, (∀ x, J (J x) = -x) ∧
    (∀ x y, EF.baseChange ℝ (J x) (J y) = EF.baseChange ℝ x y) ∧
    (∀ x, x ≠ 0 → 0 < EF.baseChange ℝ (J x) x) ∧
    ∀ (a : 𝓞 E) (A : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ ⊗[ℤ] M) (t : ℂ), (∀ x : M, A (1 ⊗ₜ x) = 1 ⊗ₜ (a • x)) →
      t = ∑ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ => τ (H.rt : E) = H.rt0),
        (((1 : ℕ) : ℂ) * τ (a : E) + ((0 : ℕ) : ℂ) * starRingEnd ℂ (τ (a : E))) →
      J ∘ₗ A = A ∘ₗ J ∧ LinearMap.trace ℝ _ A = 2 * t.re ∧ LinearMap.trace ℝ _ (J ∘ₗ A) = -2 * t.im := by
  obtain ⟨hre, him⟩ := principal_root_re_zero_im_sq H
  set s := H.rt0.im with hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hc
  have hRR : ∀ v, act M H.rt (act M H.rt v) = -(s ^ 2 • v) := fun v => by
    rw [act_act, ← pow_two, H.rt_sq, act_neg, act_natCast, him]
  have hadj : ∀ (a : 𝓞 E) v w, EF.baseChange ℝ (act M a v) w = EF.baseChange ℝ v (act M (H.bar a) w) := by
    intro a v w
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul r x =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' h h' => simp only [map_add, h, h']
      | tmul r' y => simp [adj]
  have hpos : ∀ v w, c * EF.baseChange ℝ (act M H.rt v) w = (trForm H).baseChange ℝ
      ((ψ.restrictScalars ℤ).baseChange ℝ v) ((ψ.restrictScalars ℤ).baseChange ℝ w) := by
    intro v w
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' h h' => simp only [map_add, LinearMap.add_apply, mul_add, h, h']
    | tmul r x =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' h h' => simp only [map_add, mul_add, h, h']
      | tmul r' y => simp [← hEF, _root_.mul_assoc]
  refine ⟨s⁻¹ • act M H.rt, fun x => ?_, fun x y => ?_, fun x hx => ?_, fun a A t hA ht => ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, hRR, smul_neg, smul_smul]
    rw [show s⁻¹ * (s⁻¹ * s ^ 2) = 1 by field_simp, one_smul]
  · simp only [LinearMap.smul_apply, map_smul, hadj, bar_rt, act_neg, hRR, neg_neg, smul_eq_mul]
    field_simp
  · have hi : Function.Injective ((ψ.restrictScalars ℤ).baseChange ℝ) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hψ
    have h := trForm_baseChange_pos H ((map_ne_zero_iff _ hi).2 hx)
    rw [← hpos] at h
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have h2 := div_pos h hc
    have hc0 : (c : ℝ) ≠ 0 := left_ne_zero_of_mul hc.ne'
    rw [mul_div_mul_left _ _ hc0] at h2
    rwa [inv_mul_eq_div]
  · obtain rfl := eq_act a A hA
    simp only [Nat.cast_one, _root_.one_mul, Nat.cast_zero, zero_mul, add_zero] at ht
    refine ⟨?_, ?_, ?_⟩
    · refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, act_act, _root_.mul_comm]
    · have h := congrArg Complex.re (sum_add_conj_eq_trace H a)
      rw [Finset.sum_add_distrib, ← map_sum, ← ht] at h
      rw [trace_act ψ hψ hr]
      simp at h
      linarith
    · have h1 : (s⁻¹ • act M H.rt) ∘ₗ act M a = s⁻¹ • act M (H.rt * a) := by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, act_act]
      have h := congrArg Complex.re (sum_add_conj_eq_trace H (H.rt * a))
      have h2 : ∑ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ => τ (H.rt : E) = H.rt0), τ ((H.rt * a : 𝓞 E) : E) =
          H.rt0 * t := by
        rw [ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [coe_mul', map_mul, (Finset.mem_filter.1 hτ).2]
      rw [Finset.sum_add_distrib, ← map_sum, h2] at h
      rw [h1, map_smul, trace_act ψ hψ hr, smul_eq_mul]
      simp [hre, ← hs] at h
      rw [← h]
      field_simp
      ring
end GlobalTheory.PrincipalDatum
