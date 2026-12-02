-- Prove2me | solution 1 for GlobalTheory.SW.Repro.integral_mul_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:21:36.402239+00:00
-- url     : https://prove2.me/submissions/b836a5d8-c746-47ff-8182-617b2154ce72

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_72.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlabStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighestStatement
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Theorems.hex_7a.hex_23.Thm_GlobalTheory_SW_Repro_exists_mean
import Theorems.hex_58.hex_22.Thm_GlobalTheory_SW_Repro_unitary_of_gram_eq
import Theorems.hex_ce.hex_cb.Thm_GlobalTheory_SW_Repro_differentiable_lmulC
import Theorems.hex_04.hex_2e.Thm_GlobalTheory_SW_Repro_lmulC_rmul
import Theorems.hex_fe.hex_73.Thm_GlobalTheory_SW_Repro_lmulC_div
import Theorems.hex_b2.hex_e6.Thm_GlobalTheory_SW_Repro_isAddHaarMeasure_volume
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_cd.hex_3a.Thm_GlobalTheory_lowest_weight_function_mul_eq
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Repro
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.Repro
theorem _root_.solution (la : Wt X.Ψ r) {x₀ : Frame X.Ψ r}
    (hx₀ : ∀ τ : X.Ψ, gram τ.1 X.Gm (mat x₀ τ) = sgnM X) (hx₀' : x₀ ∈ X.dom)
    {S : Set (Frame X.Ψ r)} (hS : IsOpen S) (hSU : S ⊆ X.dom)
    (hu : ∀ u, X.IsUnitaryC u → MeasurePreserving (X.lmulC u) volume volume ∧
      (∀ x, X.lmulC u x ∈ S ↔ x ∈ S) ∧ ∀ x, X.lmulC u x ∈ X.dom ↔ x ∈ X.dom)
    (κ : Frame X.Ψ r → Frame X.Ψ r → ℂ)
    (hinv : ∀ u, X.IsUnitaryC u → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom,
      κ (X.lmulC u x₁) (X.lmulC u x₂) = κ x₁ x₂)
    (hsym : ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, κ x₂ x₁ = conj (κ x₁ x₂))
    (hhol : ∀ x₂ ∈ X.dom, DifferentiableOn ℂ (fun x₁ => κ x₁ x₂) X.dom ∧
      ∀ x₁ ∈ X.dom, ∀ b ∈ Bor X.Ψ r, κ (rmul x₁ b) x₂ = bchar la b * κ x₁ x₂)
    (hint : IntegrableOn (κ x₀) S volume) (F : Frame X.Ψ r → ℂ)
    (hF : DifferentiableOn ℂ F X.dom)
    (hB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, F (rmul x b) = bchar la b * F x)
    (C : ℝ) (hC : ∀ x ∈ S, ‖F x‖ ≤ C) :
    (∫ x in S, κ x₀ x * F x) * κ x₀ x₀ = (∫ x in S, κ x₀ x * κ x x₀) * F x₀ := by
  have _ := isAddHaarMeasure_volume X
  let T : (X.Ψ → Fin r → ℂ) → X.Ψ → Matrix (Fin r) (Fin r) ℂ :=
    fun t τ => mat x₀ τ * Matrix.diagonal (t τ) * (mat x₀ τ)⁻¹
  have hdet : ∀ τ, IsUnit (mat x₀ τ).det := fun τ => isUnit_iff_ne_zero.2 (hx₀' τ).1
  have hTu : ∀ t, (∀ τ i, ‖t τ i‖ = 1) → X.IsUnitaryC (T t) := by
    intro t ht τ v w
    refine unitary_of_gram_eq X τ.1 (hx₀' τ).1 ?_ v w
    rw [FrameDegreeData.gram_mul, hx₀ τ, sgnM, Matrix.diagonal_transpose, Matrix.diagonal_map (map_zero _),
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    have h := Complex.mul_conj' (t τ a)
    rw [ht, Complex.ofReal_one] at h
    linear_combination ((sgn X.p0 a : ℝ) : ℂ) * h
  have hT0 : ∀ t, X.lmulC (T t) x₀ = rmul x₀ fun τ => Matrix.diagonal (t τ) := fun t =>
    lmulC_div X x₀ (rmul x₀ fun τ => Matrix.diagonal (t τ)) hx₀'
  have hbor : ∀ t : X.Ψ → Fin r → ℂ, (∀ τ i, ‖t τ i‖ = 1) →
      (fun τ => Matrix.diagonal (t τ) : Frame X.Ψ r) ∈ Bor X.Ψ r := by
    intro t ht τ
    refine ⟨?_, fun a c h => Matrix.diagonal_apply_ne _ h.ne'⟩
    change (Matrix.diagonal (t τ)).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ h => by simpa [h] using ht τ i
  have hchar : ∀ t : X.Ψ → Fin r → ℂ, bchar la (fun τ => Matrix.diagonal (t τ) : Frame X.Ψ r) =
      ∏ τ, ∏ i, t τ i ^ la τ i := fun t => by simp [bchar]
  have hnorm : ∀ t : X.Ψ → Fin r → ℂ, (∀ τ i, ‖t τ i‖ = 1) → ‖∏ τ, ∏ i, t τ i ^ la τ i‖ = 1 :=
    fun t ht => by simp [norm_prod, ht]
  have hk : ∀ t : X.Ψ → Fin r → ℂ, (∀ τ i, ‖t τ i‖ = 1) → ∀ x ∈ X.dom,
      κ x₀ (X.lmulC (T t) x) * ∏ τ, ∏ i, t τ i ^ la τ i = κ x₀ x := by
    intro t ht x hx
    rw [← hinv _ (hTu t ht) x₀ hx₀' x hx, hT0,
      (hhol _ (((hu _ (hTu t ht)).2.2 x).2 hx)).2 x₀ hx₀' _ (hbor t ht), hchar, mul_comm]
  have hc1 : ∀ (t : X.Ψ → Fin r → Circle) τ i, ‖(t τ i : ℂ)‖ = 1 := fun t τ i => Circle.norm_coe _
  have a1 : Continuous (Function.uncurry fun t : X.Ψ → Fin r → Circle =>
      X.lmulC (T fun τ i => t τ i)) := by
    refine continuous_pi fun τ => continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Function.uncurry, Data.lmulC, T, Matrix.mul_apply (N := (mat x₀ τ)⁻¹),
      Matrix.mul_apply (N := mat _ τ), Matrix.mul_diagonal]
    simp only [mat, Matrix.of_apply]
    fun_prop
  have a2 : ∀ (s t : X.Ψ → Fin r → Circle) x, X.lmulC (T fun τ i => (t * s) τ i) x =
      X.lmulC (T fun τ i => t τ i) (X.lmulC (T fun τ i => s τ i) x) := by
    intro s t x
    funext τ
    change (mat x₀ τ * Matrix.diagonal (fun i => ((t τ i * s τ i : Circle) : ℂ)) * (mat x₀ τ)⁻¹ *
      mat x τ : Matrix (Fin r) (Fin r) ℂ) =
      mat x₀ τ * Matrix.diagonal (fun i => (t τ i : ℂ)) * (mat x₀ τ)⁻¹ *
        (mat x₀ τ * Matrix.diagonal (fun i => (s τ i : ℂ)) * (mat x₀ τ)⁻¹ * mat x τ)
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (hdet τ), Circle.coe_mul,
      ← Matrix.diagonal_mul_diagonal]
  have a3 : Continuous fun t : X.Ψ → Fin r → Circle => ∏ τ, ∏ i, (t τ i : ℂ) ^ la τ i := by
    refine continuous_finset_prod _ fun τ _ => continuous_finset_prod _ fun i _ => ?_
    exact Continuous.zpow₀ (by fun_prop) _ fun t => Or.inl (Circle.coe_ne_zero _)
  have a4 : ∀ s t : X.Ψ → Fin r → Circle, ∏ τ, ∏ i, ((t * s) τ i : ℂ) ^ la τ i =
      (∏ τ, ∏ i, (t τ i : ℂ) ^ la τ i) * ∏ τ, ∏ i, (s τ i : ℂ) ^ la τ i := by
    intro s t
    simp only [Pi.mul_apply, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]
  obtain ⟨G, hG, hGT, hGB, hG0, hGI⟩ := exists_mean (K := X.Ψ → Fin r → Circle) volume
    (FourierCoefficientDomain.isOpen_dom X) hS hSU (fun t => X.lmulC (T fun τ i => t τ i)) a1
    (fun t => differentiable_lmulC X _) a2 (fun t x hx => ((hu _ (hTu _ (hc1 t))).2.2 x).2 hx)
    (fun t => (hu _ (hTu _ (hc1 t))).2.1) (fun t => (hu _ (hTu _ (hc1 t))).1)
    (fun t => ∏ τ, ∏ i, (t τ i : ℂ) ^ la τ i) a3 (fun t => hnorm _ (hc1 t)) a4 (κ x₀) F hint
    (fun t x hx => hk _ (hc1 t) x (hSU hx)) hF C hC
  have hG0' : G x₀ = F x₀ := hG0 x₀ fun t => by
    rw [hT0, hB x₀ hx₀' _ (hbor _ (hc1 t)), hchar]
  have key := lowest_weight_function_mul_eq X la x₀ hx₀ hx₀' G (fun x => κ x x₀) hG
    (hhol x₀ hx₀').1 (fun x hx b hb => hGB _ _ _ fun t => by
      rw [lmulC_rmul, hB _ (((hu _ (hTu _ (hc1 t))).2.2 x).2 hx) b hb])
    (hhol x₀ hx₀').2
    (fun t ht x hx => hGT (fun τ i => ⟨t τ i, mem_sphere_zero_iff_norm.2 (ht τ i)⟩) x)
    (fun t ht x hx => by
      have h := congrArg conj (hk t ht x hx)
      rw [map_mul, ← hsym x₀ hx₀' x hx,
        ← hsym x₀ hx₀' _ (((hu _ (hTu t ht)).2.2 x).2 hx)] at h
      have h1 := Complex.mul_conj' (∏ τ, ∏ i, t τ i ^ la τ i)
      rw [hnorm t ht, Complex.ofReal_one] at h1
      rw [← h]
      change κ (X.lmulC (T t) x) x₀ = _
      linear_combination (-κ (X.lmulC (T t) x) x₀) * h1)
  rw [← hGI, ← integral_mul_const, ← integral_mul_const]
  refine setIntegral_congr_fun hS.measurableSet fun x hx => ?_
  beta_reduce
  rw [mul_assoc, key x (hSU hx), hG0', mul_assoc]
end GlobalTheory.SW.Repro
