-- Prove2me | solution 1 for first_order_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:40.313963+00:00
-- url     : https://prove2.me/submissions/725a4a44-484a-482f-a68d-c8f5e5d850c3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_90.hex_35.Thm_star_apply_of_eigen

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {W U₀ L₀ : E →L[ℂ] E} (hU : U₀ ∈ unitary (E →L[ℂ] E)) {e u z : ℂ}
    (he : ‖e‖ = 1) (hz : z = e * u) {K : Submodule ℂ E} (heig : ∀ k ∈ K, U₀ k = e • k)
    {σ h ρ lam Λ : ℝ} (hσ : σ ^ 2 = 1) (hu : σ * u.im ≤ 0)
    (hR : ‖W - U₀ - ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀))‖ ≤ h * ρ)
    (hpos : ∀ k ∈ K, lam * ‖k‖ ^ 2 ≤ RCLike.re ⟪k, L₀ k⟫_ℂ) (hΛ : ‖L₀‖ ≤ Λ) (hh : 0 ≤ h)
    {x₀ x₁ : E} (h₀ : x₀ ∈ K) (h₁ : x₁ ∈ Kᗮ) :
    ‖x₀‖ * (h * (lam * ‖x₀‖ - Λ * ‖x₁‖ - ρ * ‖x₀ + x₁‖)) ≤
      ‖x₀‖ * ‖(W - z • 1) (x₀ + x₁)‖ := by
  set x := x₀ + x₁ with hx
  set R := W - U₀ - ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀)) with hRdef
  set c : ℂ := -I * σ * conj e with hc
  have hce : conj e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_conj, he]
    have : ‖(σ : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
      nlinarith [abs_nonneg σ]
    rw [this]; ring
  have hx0x1 : ⟪x₀, x₁⟫_ℂ = 0 := (Submodule.mem_orthogonal K x₁).1 h₁ x₀ h₀
  have hx0x : ⟪x₀, x⟫_ℂ = (‖x₀‖ ^ 2 : ℝ) := by
    rw [hx, inner_add_right, hx0x1, add_zero, inner_self_eq_norm_sq_to_K]; simp
  have hstar : ∀ y, ⟪x₀, U₀ y⟫_ℂ = e * ⟪x₀, y⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      star_apply_of_eigen hU he (heig x₀ h₀), inner_smul_left, Complex.conj_conj]
  have hWsplit : (W - z • 1) x = (U₀ x - z • x) + ((σ * h : ℝ) : ℂ) • (I • U₀ (L₀ x)) + R x := by
    simp only [hRdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply]
    abel
  have hinner : ⟪x₀, (W - z • 1) x⟫_ℂ = (e - z) * (‖x₀‖ ^ 2 : ℝ) +
      ((σ * h : ℝ) : ℂ) * I * e * (⟪x₀, L₀ x₀⟫_ℂ + ⟪x₀, L₀ x₁⟫_ℂ) + ⟪x₀, R x⟫_ℂ := by
    rw [hWsplit, inner_add_right, inner_add_right, inner_sub_right, hstar, inner_smul_right,
      hx0x, inner_smul_right, inner_smul_right, hstar, hx, map_add, inner_add_right]
    ring
  -- the real part of `c ⟪x₀, (W - z) x⟫`
  have hre : RCLike.re (c * ⟪x₀, (W - z • 1) x⟫_ℂ) =
      -σ * u.im * ‖x₀‖ ^ 2 + h * RCLike.re ⟪x₀, L₀ x₀⟫_ℂ + h * RCLike.re ⟪x₀, L₀ x₁⟫_ℂ +
        RCLike.re (c * ⟪x₀, R x⟫_ℂ) := by
    rw [hinner, hz]
    have h1 : c * ((e - e * u) * (‖x₀‖ ^ 2 : ℝ)) = (-I * σ * (1 - u)) * (‖x₀‖ ^ 2 : ℝ) := by
      rw [hc]
      calc -I * σ * conj e * ((e - e * u) * (‖x₀‖ ^ 2 : ℝ))
          = -I * σ * (conj e * e) * (1 - u) * (‖x₀‖ ^ 2 : ℝ) := by ring
        _ = _ := by rw [hce]; ring
    have h2 : c * (((σ * h : ℝ) : ℂ) * I * e * (⟪x₀, L₀ x₀⟫_ℂ + ⟪x₀, L₀ x₁⟫_ℂ)) =
        (h : ℂ) * (⟪x₀, L₀ x₀⟫_ℂ + ⟪x₀, L₀ x₁⟫_ℂ) := by
      rw [hc]
      have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
      calc -I * σ * conj e * (((σ * h : ℝ) : ℂ) * I * e * (⟪x₀, L₀ x₀⟫_ℂ + ⟪x₀, L₀ x₁⟫_ℂ))
          = -(I * I) * (σ : ℂ) ^ 2 * (conj e * e) * h *
              (⟪x₀, L₀ x₀⟫_ℂ + ⟪x₀, L₀ x₁⟫_ℂ) := by push_cast; ring
        _ = _ := by rw [hσc, hce, Complex.I_mul_I]; ring
    rw [mul_add, mul_add, h1, h2]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  -- lower bounds for the pieces
  have hb1 : 0 ≤ -σ * u.im * ‖x₀‖ ^ 2 := by
    have := sq_nonneg ‖x₀‖
    nlinarith
  have hb2 : h * (lam * ‖x₀‖ ^ 2) ≤ h * RCLike.re ⟪x₀, L₀ x₀⟫_ℂ :=
    mul_le_mul_of_nonneg_left (hpos x₀ h₀) hh
  have hb3 : -(h * (‖x₀‖ * (Λ * ‖x₁‖))) ≤ h * RCLike.re ⟪x₀, L₀ x₁⟫_ℂ := by
    have : |RCLike.re ⟪x₀, L₀ x₁⟫_ℂ| ≤ ‖x₀‖ * (Λ * ‖x₁‖) :=
      (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((L₀.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))) (norm_nonneg _)))
    have := neg_abs_le (RCLike.re ⟪x₀, L₀ x₁⟫_ℂ)
    nlinarith
  have hb4 : -(‖x₀‖ * (h * ρ * ‖x‖)) ≤ RCLike.re (c * ⟪x₀, R x⟫_ℂ) := by
    have : |RCLike.re (c * ⟪x₀, R x⟫_ℂ)| ≤ ‖x₀‖ * (h * ρ * ‖x‖) := by
      refine (RCLike.abs_re_le_norm _).trans ?_
      rw [norm_mul, hcn, one_mul]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (norm_nonneg _))
    linarith [neg_abs_le (RCLike.re (c * ⟪x₀, R x⟫_ℂ))]
  have hup : RCLike.re (c * ⟪x₀, (W - z • 1) x⟫_ℂ) ≤ ‖x₀‖ * ‖(W - z • 1) x‖ := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_mul, hcn, one_mul]
    exact norm_inner_le_norm _ _
  have : ‖x₀‖ * (h * (lam * ‖x₀‖ - Λ * ‖x₁‖ - ρ * ‖x‖)) =
      h * (lam * ‖x₀‖ ^ 2) - h * (‖x₀‖ * (Λ * ‖x₁‖)) - ‖x₀‖ * (h * ρ * ‖x‖) := by ring
  rw [this]
  linarith
