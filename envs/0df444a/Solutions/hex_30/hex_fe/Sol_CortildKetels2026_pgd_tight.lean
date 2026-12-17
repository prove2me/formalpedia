-- Prove2me | solution 1 for CortildKetels2026.pgd_tight
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:43:45.214054+00:00
-- url     : https://prove2.me/submissions/5b3934f7-2fcd-4753-9c8a-64185e1d45c1

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem quad_grad (a t : ℝ) : ∇ (fun s : ℝ => a * s ^ 2) t = 2 * a * t := by
  rw [gradient_eq_deriv']
  exact (((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by push_cast; ring)).deriv

theorem quad_LSmooth' (a L : ℝ) (haL : |2 * a| ≤ L) :
    LSmooth L (fun s : ℝ => a * s ^ 2) := by
  refine ⟨fun t => ((hasDerivAt_pow 2 t).const_mul a).differentiableAt, fun x y => ?_⟩
  rw [quad_grad, quad_grad, show 2 * a * x - 2 * a * y = (2 * a) * (x - y) by ring, norm_mul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right haL (norm_nonneg _)

theorem pgd_tight_arch (L m μ γ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hm : -μ ≤ m) (hmL : -L ≤ m ∧ m ≤ L)
    (hγ : 0 < γ) (hγL : γ ≤ 1 / L) (x : ℝ) :
    let f : ℝ → ℝ := fun t => -(m / 2) * t ^ 2
    let h : ℝ → EReal := fun t => (((μ + m) / 2 * t ^ 2 : ℝ) : EReal)
    LSmooth L f ∧ WeaklyConvex m f ∧ ProperExt h ∧ LowerSemicontinuous h ∧ ConvexExt h ∧
      IsGLB (Set.range fun z => (f z : EReal) + h z) ((0 : ℝ) : EReal) ∧
      (∀ z, ∀ g ∈ subdiff h z,
        (f z : EReal) + h z - ((0 : ℝ) : EReal) ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal)) ∧
      IsProx h γ (x - γ • ∇ f x) ((1 + γ * m) * x / (1 + γ * (μ + m))) ∧
      (f ((1 + γ * m) * x / (1 + γ * (μ + m))) : EReal) + h ((1 + γ * m) * x / (1 + γ * (μ + m)))
          - ((0 : ℝ) : EReal)
        = ((((1 + γ * m) / (1 + γ * m + γ * μ)) ^ 2 : ℝ) : EReal) * ((f x : EReal) + h x - ((0 : ℝ) : EReal)) := by
  intro f h
  have _hL := hL
  have _hγL := hγL
  have hc : 0 ≤ μ + m := by linarith
  have hD : 0 < 1 + γ * (μ + m) := by positivity
  have hgf : ∀ t, ∇ f t = -m * t := by
    intro t; show ∇ (fun s : ℝ => -(m / 2) * s ^ 2) t = _; rw [quad_grad]; ring
  have hF : ∀ t, (f t : EReal) + h t = ((μ / 2 * t ^ 2 : ℝ) : EReal) := by
    intro t; simp only [f, h, ← EReal.coe_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact quad_LSmooth' _ _ (by rw [abs_le]; constructor <;> linarith)
  · have : (fun x : ℝ => f x + m / 2 * ‖x‖ ^ 2) = fun _ => 0 := by
      funext s; simp only [f, Real.norm_eq_abs, sq_abs]; ring
    unfold WeaklyConvex; rw [this]; exact convexOn_const 0 convex_univ
  · exact ⟨⟨0, EReal.coe_ne_top _⟩, fun z => EReal.coe_ne_bot _⟩
  · exact (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous
  · intro a b t ht0 ht1
    simp only [h, smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [mul_nonneg (mul_nonneg hc ht0) (mul_nonneg (sub_nonneg.2 ht1) (sq_nonneg (a - b)))]
  · simp only [hF]
    refine ⟨?_, fun b hb => hb ⟨0, by simp⟩⟩
    rintro _ ⟨z, rfl⟩
    exact EReal.coe_le_coe_iff.2 (by positivity)
  · intro z g hg
    have hs : ∀ s : ℝ, 0 ≤ (2 * ((μ + m) / 2) * z - g) * s + (μ + m) / 2 * s ^ 2 := by
      intro s
      have := hg (z + s)
      simp only [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
      simp only [add_sub_cancel_left] at this
      have e : ⟪g, s⟫ = s * g := by simp
      rw [e] at this; nlinarith
    set d := 2 * ((μ + m) / 2) * z - g
    have hd : d = 0 := by
      have h1 := hs (-d / ((μ + m) / 2 + 1))
      have hpos : 0 < (μ + m) / 2 + 1 := by positivity
      have e : d * (-d / ((μ + m) / 2 + 1)) + (μ + m) / 2 * (-d / ((μ + m) / 2 + 1)) ^ 2
          = -d ^ 2 / ((μ + m) / 2 + 1) ^ 2 := by field_simp; ring
      rw [e] at h1
      have : d ^ 2 ≤ 0 := by
        have := (le_div_iff₀ (by positivity)).1 (show (0:ℝ) ≤ -d ^ 2 / ((μ + m) / 2 + 1) ^ 2 from h1)
        linarith
      nlinarith [sq_nonneg d]
    have hgz : g = (μ + m) * z := by simp only [d] at hd; linarith
    rw [hF, hgf, hgz, Real.norm_eq_abs, sq_abs, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg z]
  · intro z
    rw [hgf, smul_eq_mul]
    simp only [h, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have key : (μ + m) / 2 * z ^ 2 + (z - (x - γ * (-m * x))) ^ 2 / (2 * γ)
        - ((μ + m) / 2 * ((1 + γ * m) * x / (1 + γ * (μ + m))) ^ 2
          + ((1 + γ * m) * x / (1 + γ * (μ + m)) - (x - γ * (-m * x))) ^ 2 / (2 * γ))
        = (1 + γ * (μ + m)) / (2 * γ) * (z - (1 + γ * m) * x / (1 + γ * (μ + m))) ^ 2 := by
      field_simp; ring
    have : 0 ≤ (1 + γ * (μ + m)) / (2 * γ) * (z - (1 + γ * m) * x / (1 + γ * (μ + m))) ^ 2 := by
      positivity
    linarith
  · rw [hF, hF, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
    congr 1
    have : 1 + γ * m + γ * μ = 1 + γ * (μ + m) := by ring
    rw [this]; field_simp; ring

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution (L m μ γ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hm : -μ ≤ m) (hmL : -L ≤ m ∧ m ≤ L)
    (hγ : 0 < γ) (hγL : γ ≤ 1 / L) (x : ℝ) :
    let f : ℝ → ℝ := fun t => -(m / 2) * t ^ 2
    let h : ℝ → EReal := fun t => (((μ + m) / 2 * t ^ 2 : ℝ) : EReal)
    LSmooth L f ∧ WeaklyConvex m f ∧ ProperExt h ∧ LowerSemicontinuous h ∧ ConvexExt h ∧
      IsGLB (Set.range fun z => (f z : EReal) + h z) ((0 : ℝ) : EReal) ∧
      (∀ z, ∀ g ∈ subdiff h z,
        (f z : EReal) + h z - ((0 : ℝ) : EReal) ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal)) ∧
      IsProx h γ (x - γ • ∇ f x) ((1 + γ * m) * x / (1 + γ * (μ + m))) ∧
      (f ((1 + γ * m) * x / (1 + γ * (μ + m))) : EReal) + h ((1 + γ * m) * x / (1 + γ * (μ + m)))
          - ((0 : ℝ) : EReal)
        = ((((1 + γ * m) / (1 + γ * m + γ * μ)) ^ 2 : ℝ) : EReal) * ((f x : EReal) + h x - ((0 : ℝ) : EReal)) := by
  apply CortildKetels2026.pgd_tight_arch <;> assumption
