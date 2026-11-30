-- Prove2me | solution 1 for dirichletEigenvalue_image_ball_le_of_dilation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:15.517899+00:00
-- url     : https://prove2.me/submissions/f8539ba6-0cf3-47a1-bb81-cf5bdf9e0add

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
public import Theorems.hex_6a.hex_e9.Thm_exists_holomorphic_inverse
public import Theorems.hex_67.hex_95.Thm_dirichletEigenvalue_le_of_biholomorphic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ ζ ∈ ball (0 : ℂ) r,
      (s / r) ^ 2 * ‖deriv F (((s / r : ℝ) : ℂ) * ζ)‖ ^ 2 ≤ M * ‖deriv F ζ‖ ^ 2) (j : ℕ) :
    dirichletEigenvalue (F '' ball 0 r) j ≤
      ENNReal.ofReal M * dirichletEigenvalue (F '' ball 0 s) j := by
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hpc : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  obtain ⟨H, hHd, -, hHF, -⟩ := exists_holomorphic_inverse isOpen_ball hpc
    (hF.mono hball1) (hinj.mono hball1)
  have hopen : ∀ ρ : ℝ, ρ ≤ 1 → IsOpen (F '' ball 0 ρ) := fun ρ hρ =>
    isOpen_image_of_injOn isOpen_ball hpc
      (hF.mono hball1) (hinj.mono hball1) (ball_subset_ball hρ) isOpen_ball
  have hr1 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (hrs.trans hs)
  have hs1 : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball hs
  set c : ℝ := s / r with hc
  have hc0 : 0 < c := div_pos (hr.trans_le hrs) hr
  have hcr : c * r = s := by rw [hc]; field_simp
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hnorm : ∀ ζ : ℂ, ‖(c : ℂ) * ζ‖ = c * ‖ζ‖ := fun ζ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hnorm' : ∀ ζ : ℂ, ‖(c : ℂ)⁻¹ * ζ‖ = c⁻¹ * ‖ζ‖ := fun ζ => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hbc : ∀ ζ ∈ ball (0 : ℂ) r, (c : ℂ) * ζ ∈ ball (0 : ℂ) s := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [hnorm, ← hcr]; exact mul_lt_mul_of_pos_left hζ hc0
  have hbc' : ∀ ξ ∈ ball (0 : ℂ) s, (c : ℂ)⁻¹ * ξ ∈ ball (0 : ℂ) r := fun ξ hξ => by
    rw [mem_ball_zero_iff] at hξ ⊢
    rw [hnorm', inv_mul_lt_iff₀ hc0, hcr]; exact hξ
  set Φ : ℂ → ℂ := fun w => F ((c : ℂ) * H w) with hΦ
  set Ψ : ℂ → ℂ := fun w => F ((c : ℂ)⁻¹ * H w) with hΨ
  have hHFr : ∀ ζ ∈ ball (0 : ℂ) r, H (F ζ) = ζ := fun ζ hζ => hHF ζ (hr1 hζ)
  have hHFs : ∀ ξ ∈ ball (0 : ℂ) s, H (F ξ) = ξ := fun ξ hξ => hHF ξ (hs1 hξ)
  -- `H` is differentiable at points of `F(𝔻)`
  have hHat : ∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ H (F ζ) := fun ζ hζ =>
    (hHd (F ζ) ⟨ζ, hζ, rfl⟩).differentiableAt ((hopen 1 le_rfl).mem_nhds ⟨ζ, hζ, rfl⟩)
  refine dirichletEigenvalue_le_of_biholomorphic (hopen r (hrs.trans hs)) (Φ := Φ) (Ψ := Ψ)
    ?_ ?_ ?_ ?_ ?_ ?_ hM0 ?_ j
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hFd : DifferentiableAt ℂ F ((c : ℂ) * H (F ζ)) := by
      rw [hHFr ζ hζ]
      exact hF.differentiableAt (hU.mem_nhds (hball1 (hs1 (hbc ζ hζ))))
    exact (hFd.comp (F ζ) ((differentiableAt_const _).mul (hHat ζ (hr1 hζ)))).differentiableWithinAt
  · rintro _ ⟨ζ₁, h₁, rfl⟩ _ ⟨ζ₂, h₂, rfl⟩ h
    simp only [hΦ, hHFr ζ₁ h₁, hHFr ζ₂ h₂] at h
    have := hinj (hball1 (hs1 (hbc ζ₁ h₁))) (hball1 (hs1 (hbc ζ₂ h₂))) h
    rw [mul_left_cancel₀ hcC this]
  · ext w
    constructor
    · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      exact ⟨(c : ℂ) * ζ, hbc ζ hζ, by simp only [hΦ, hHFr ζ hζ]⟩
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨F ((c : ℂ)⁻¹ * ξ), ⟨_, hbc' ξ hξ, rfl⟩, ?_⟩
      simp only [hΦ, hHFr _ (hbc' ξ hξ), mul_inv_cancel_left₀ hcC]
  · have hHc : ContinuousOn H (F '' ball 0 s) := hHd.continuousOn.mono (image_mono hs1)
    refine hF.continuousOn.comp (continuousOn_const.mul hHc) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    show (c : ℂ)⁻¹ * H (F ξ) ∈ U
    rw [hHFs ξ hξ]
    exact hball1 (hr1 (hbc' ξ hξ))
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨(c : ℂ)⁻¹ * ξ, hbc' ξ hξ, by simp only [hΨ, hHFs ξ hξ]⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    simp only [hΦ, hΨ, hHFs ξ hξ, hHFr _ (hbc' ξ hξ), mul_inv_cancel_left₀ hcC]
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hζ1 := hr1 hζ
    have hHw : HasDerivAt H (deriv H (F ζ)) (F ζ) := (hHat ζ hζ1).hasDerivAt
    have hFζ : HasDerivAt F (deriv F ζ) (H (F ζ)) := by
      rw [hHF ζ hζ1]
      exact (hF.differentiableAt (hU.mem_nhds (hball1 hζ1))).hasDerivAt
    have hid : (fun w => F (H w)) =ᶠ[𝓝 (F ζ)] id := by
      filter_upwards [(hopen 1 le_rfl).mem_nhds ⟨ζ, hζ1, rfl⟩]
      rintro _ ⟨ξ, hξ, rfl⟩
      simp [hHF ξ hξ]
    have hprod : deriv F ζ * deriv H (F ζ) = 1 :=
      (hFζ.comp (F ζ) hHw).unique ((hasDerivAt_id (F ζ)).congr_of_eventuallyEq hid)
    have hFc : HasDerivAt F (deriv F ((c : ℂ) * H (F ζ))) ((c : ℂ) * H (F ζ)) := by
      rw [hHF ζ hζ1]
      exact (hF.differentiableAt (hU.mem_nhds (hball1 (hs1 (hbc ζ hζ))))).hasDerivAt
    have hΦd := hFc.comp (F ζ) (hHw.const_mul (c : ℂ))
    rw [show Φ = F ∘ fun w => (c : ℂ) * H w from rfl, hΦd.deriv, hHF ζ hζ1]
    have hMζ := hM ζ hζ
    have hn : ‖deriv F ζ‖ * ‖deriv H (F ζ)‖ = 1 := by
      rw [← norm_mul, hprod, norm_one]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have hH0 : 0 ≤ ‖deriv H (F ζ)‖ ^ 2 := sq_nonneg _
    calc (‖deriv F ((c : ℂ) * ζ)‖ * (c * ‖deriv H (F ζ)‖)) ^ 2
        = c ^ 2 * ‖deriv F ((c : ℂ) * ζ)‖ ^ 2 * ‖deriv H (F ζ)‖ ^ 2 := by ring
      _ ≤ M * ‖deriv F ζ‖ ^ 2 * ‖deriv H (F ζ)‖ ^ 2 := by gcongr
      _ = M * (‖deriv F ζ‖ * ‖deriv H (F ζ)‖) ^ 2 := by ring
      _ = M := by rw [hn]; ring
