-- Prove2me | solution 1 for dirichletEnergy_pullback_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:22:47.905819+00:00
-- url     : https://prove2.me/submissions/80b8d53e-bb03-474a-a82e-cd940eb1e31c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_92.hex_18.Thm_lintegral_image_holomorphic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ∀ z, z ∉ Ω → Ω.indicator (fun z => u (Φ z)) =ᶠ[𝓝 z] 0) :
    dirichletEnergy (Ω.indicator (fun z => u (Φ z))) ≤ dirichletEnergy u := by
  set v := Ω.indicator (fun z => u (Φ z)) with hvdef
  unfold dirichletEnergy
  have hsupp : Function.support (fun z => ‖fderiv ℝ v z‖ₑ ^ 2) ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    apply hz
    show ‖fderiv ℝ v z‖ₑ ^ 2 = 0
    rw [(hv z hzΩ).fderiv_eq, show (0 : ℂ → ℝ) = fun _ => (0 : ℝ) from rfl, fderiv_const_apply,
      ← ofReal_norm_eq_enorm]
    simp
  rw [← setLIntegral_eq_of_support_subset hsupp]
  calc ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ 2
      ≤ ∫⁻ z in Ω, ENNReal.ofReal (‖deriv Φ z‖ ^ 2) * ‖fderiv ℝ u (Φ z)‖ₑ ^ 2 := by
        refine setLIntegral_mono' hΩ.measurableSet fun z hz => ?_
        have heq : v =ᶠ[𝓝 z] fun y => u (Φ y) := by
          filter_upwards [hΩ.mem_nhds hz] with y hy
          rw [hvdef, Set.indicator_of_mem hy]
        have hΦd : HasFDerivAt Φ
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Φ z)).restrictScalars ℝ) z :=
          (hΦ.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
        have hud : HasFDerivAt u (fderiv ℝ u (Φ z)) (Φ z) :=
          ((hu.differentiable (by simp)) (Φ z)).hasFDerivAt
        rw [heq.fderiv_eq, show (fun y => u (Φ y)) = u ∘ Φ from rfl, (hud.comp z hΦd).fderiv]
        have hn : ‖(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Φ z)).restrictScalars ℝ‖
            = ‖deriv Φ z‖ := by
          rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_smulRight_apply,
            norm_one, one_mul]
        have hle := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ u (Φ z))
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Φ z)).restrictScalars ℝ)
        rw [hn] at hle
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 := norm_nonneg ((fderiv ℝ u (Φ z)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Φ z)).restrictScalars ℝ))
        calc _ ≤ (‖fderiv ℝ u (Φ z)‖ * ‖deriv Φ z‖) ^ 2 := pow_le_pow_left₀ h0 hle 2
          _ = _ := by ring
    _ = ∫⁻ w in Φ '' Ω, ‖fderiv ℝ u w‖ₑ ^ 2 :=
        (lintegral_image_holomorphic hΩ hΦ hinj (fun w => ‖fderiv ℝ u w‖ₑ ^ 2)).symm
    _ ≤ ∫⁻ w, ‖fderiv ℝ u w‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
