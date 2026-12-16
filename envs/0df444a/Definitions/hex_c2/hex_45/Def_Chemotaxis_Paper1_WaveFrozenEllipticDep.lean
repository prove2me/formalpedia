-- Prove2me | Definitions.hex_c2.hex_45.Def_Chemotaxis_Paper1_WaveFrozenEllipticDep
-- name    : Chemotaxis_Paper1_WaveFrozenEllipticDep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:24.843803+00:00
-- url     : https://prove2.me/theorems/c2454bab-0b27-5e13-b662-f1d9e94afb85
-- title:
--   Dependence of the frozen elliptic derivative on the profile
-- statement:
--   Define the signed kernel on $\mathbb R^2$ by
--   $$
--   J(x,y)=\begin{cases}
--   -e^{-(x-y)},&y\le x,\\
--   e^{-(y-x)},&y>x.
--   \end{cases}
--   $$
--   It represents the $x$ derivative of $e^{-|x-y|}$ off the diagonal and satisfies $|J(x,y)|\le e^{-|x-y|}$ everywhere. For every $x$, the envelope is integrable in $y$ with integral $2$, and $J(x,\cdot)g$ is integrable for every continuous bounded $g$. For a continuous bounded nonnegative profile $u$, $V_u'(x)$ is one half of the integral of $J(x,y)u(y)^\gamma$ over $\mathbb R$. For two such profiles $u$ and $v$ and every $x\in\mathbb R$,
--   $$
--   V_u'(x)-V_v'(x)=\frac12\int_{\mathbb R}J(x,y)\bigl(u(y)^\gamma-v(y)^\gamma\bigr)\,dy,\qquad
--   |V_u'(x)-V_v'(x)|\le\frac12\int_{\mathbb R}e^{-|x-y|}|u(y)^\gamma-v(y)^\gamma|\,dy.
--   $$
--
--   The kernel definition and these auxiliary estimates express and control the difference of field derivatives in terms of the pointwise difference of the production powers.
-- source:
--   Chemotaxis/Paper1/WaveFrozenEllipticDep.lean, lines 59-276, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_be.Def_Chemotaxis_Paper1_WaveEllipticMono
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The Green-kernel derivative `∂_x e^{-|x-y|}`, equal to
`-e^{-(x-y)}` for `y ≤ x` and `e^{-(y-x)}` for `y > x`.  Its absolute value is
`e^{-|x-y|}`. -/
def frozenEllipticDerivKernel (x y : ℝ) : ℝ :=
  if y ≤ x then -Real.exp (-(x - y)) else Real.exp (-(y - x))
theorem frozenEllipticDerivKernel_abs_le (x y : ℝ) :
    |frozenEllipticDerivKernel x y| ≤ Real.exp (-|x - y|) := by
  unfold frozenEllipticDerivKernel
  by_cases hyx : y ≤ x
  · simp only [hyx, if_true]
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    have : |x - y| = x - y := abs_of_nonneg (by linarith)
    rw [this]
  · simp only [hyx, if_false]
    rw [abs_of_pos (Real.exp_pos _)]
    have hxy : x < y := lt_of_not_ge hyx
    have : |x - y| = y - x := by rw [abs_of_neg (by linarith)]; ring
    rw [this]
/-- The derivative kernel representation of `frozenElliptic`.  Derived from the
committed Leibniz rule `hasDerivAt_integral_exp_neg_mul_abs_sub_general`
(specialised to `a = 1`) plus the committed kernel form
`frozenElliptic = Psi(u^γ) = ½ ∫ e^{-|x-y|} u^γ`. -/
theorem frozenElliptic_deriv_eq_kernel_integral
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    deriv (frozenElliptic p u) x =
      1 / 2 * ∫ y, frozenEllipticDerivKernel x y * (u y) ^ p.γ := by
  have hg : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  -- frozenElliptic p u = (1/2) ∫ e^{-|·-y|} (u y)^γ
  have hfun :
      frozenElliptic p u =
        fun z => 1 / 2 * ∫ y, Real.exp (-(1 : ℝ) * |z - y|) * (u y) ^ p.γ := by
    funext z
    rw [frozenElliptic_eq_kernel_integral]
  -- Leibniz: derivative of the inner integral at x
  have hLeib :
      HasDerivAt
        (fun z => ∫ y, Real.exp (-(1 : ℝ) * |z - y|) * (u y) ^ p.γ)
        (∫ y,
          if y ≤ x then
            -(1 : ℝ) * Real.exp (-(1 : ℝ) * (x - y)) * (u y) ^ p.γ
          else (1 : ℝ) * Real.exp (-(1 : ℝ) * (y - x)) * (u y) ^ p.γ) x :=
    hasDerivAt_integral_exp_neg_mul_abs_sub_general (a := 1) one_pos hg x
  have hda :
      HasDerivAt (frozenElliptic p u)
        (1 / 2 * ∫ y,
          if y ≤ x then
            -(1 : ℝ) * Real.exp (-(1 : ℝ) * (x - y)) * (u y) ^ p.γ
          else (1 : ℝ) * Real.exp (-(1 : ℝ) * (y - x)) * (u y) ^ p.γ) x := by
    rw [hfun]
    exact hLeib.const_mul (1 / 2)
  rw [hda.deriv]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun y => ?_)
  unfold frozenEllipticDerivKernel
  by_cases hyx : y ≤ x
  · simp only [hyx, if_true]
    have : -(1 : ℝ) * (x - y) = -(x - y) := by ring
    rw [this]; ring
  · simp only [hyx, if_false]
    have : -(1 : ℝ) * (y - x) = -(y - x) := by ring
    rw [this]; ring
theorem frozenEllipticDerivKernel_mul_integrable
    {g : ℝ → ℝ} (hg : IsCUnifBdd g) (x : ℝ) :
    Integrable (fun y => frozenEllipticDerivKernel x y * g y) := by
  rcases hg.2 with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hM 0)
  -- dominate by e^{-|x-y|} * M  (constant profile M is cunif-bdd)
  have hMconst : IsCUnifBdd (fun _ : ℝ => M) :=
    ⟨continuous_const, ⟨|M|, fun _ => le_refl |M|⟩⟩
  have hdom : Integrable (fun y => Real.exp (-(1 : ℝ) * |x - y|) * M) := by
    have hbase :=
      Psi_kernel_integrable_of_isCUnifBdd (u := fun _ : ℝ => M) (l := 1) one_pos hMconst x
    simpa [Real.sqrt_one] using hbase
  have hmeas : AEStronglyMeasurable
      (fun y => frozenEllipticDerivKernel x y * g y) volume := by
    have hker : AEStronglyMeasurable (fun y => frozenEllipticDerivKernel x y) volume := by
      have hpiece : StronglyMeasurable
          ((Set.Iic x).piecewise
            (fun y : ℝ => -Real.exp (-(x - y)))
            (fun y : ℝ => Real.exp (-(y - x)))) :=
        StronglyMeasurable.piecewise measurableSet_Iic
          (by fun_prop : Continuous fun y : ℝ => -Real.exp (-(x - y))).stronglyMeasurable
          (by fun_prop : Continuous fun y : ℝ => Real.exp (-(y - x))).stronglyMeasurable
      refine hpiece.aestronglyMeasurable.congr ?_
      filter_upwards with y
      unfold frozenEllipticDerivKernel Set.piecewise
      simp only [Set.mem_Iic]
    exact hker.mul hg.1.aestronglyMeasurable
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall (fun y => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |frozenEllipticDerivKernel x y| ≤ Real.exp (-(1 : ℝ) * |x - y|) := by
    have := frozenEllipticDerivKernel_abs_le x y
    have heq : Real.exp (-|x - y|) = Real.exp (-(1 : ℝ) * |x - y|) := by
      congr 1; ring
    rw [heq] at this; exact this
  have h2 : |g y| ≤ M := hM y
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_nonneg _)
/-- The derivative difference equals `½` times the kernel integrated against the
difference of the powers. -/
theorem frozenElliptic_deriv_diff_eq
    (p : CMParams) {u v : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hv : IsCUnifBdd v) (hv_nonneg : ∀ x, 0 ≤ v x) (x : ℝ) :
    deriv (frozenElliptic p u) x - deriv (frozenElliptic p v) x =
      1 / 2 * ∫ y, frozenEllipticDerivKernel x y *
        ((u y) ^ p.γ - (v y) ^ p.γ) := by
  rw [frozenElliptic_deriv_eq_kernel_integral p hu hu_nonneg,
      frozenElliptic_deriv_eq_kernel_integral p hv hv_nonneg]
  have hgu : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hgv : IsCUnifBdd (fun y => (v y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv hv_nonneg
  have hintu := frozenEllipticDerivKernel_mul_integrable hgu x
  have hintv := frozenEllipticDerivKernel_mul_integrable hgv x
  rw [← mul_sub, ← integral_sub hintu hintv]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun y => ?_)
  ring
/-- The derivative difference is bounded by `½` times the convolution of the
kernel envelope `e^{-|x-y|}` against the pointwise difference of the powers. -/
theorem frozenElliptic_deriv_diff_abs_le
    (p : CMParams) {u v : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hv : IsCUnifBdd v) (hv_nonneg : ∀ x, 0 ≤ v x) (x : ℝ) :
    |deriv (frozenElliptic p u) x - deriv (frozenElliptic p v) x| ≤
      1 / 2 * ∫ y, Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ| := by
  rw [frozenElliptic_deriv_diff_eq p hu hu_nonneg hv hv_nonneg]
  have hgu : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hgv : IsCUnifBdd (fun y => (v y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv hv_nonneg
  have hdiff_cunif : IsCUnifBdd (fun y => (u y) ^ p.γ - (v y) ^ p.γ) := by
    refine ⟨hgu.1.sub hgv.1, ?_⟩
    rcases hgu.2 with ⟨Mu, hMu⟩
    rcases hgv.2 with ⟨Mv, hMv⟩
    exact ⟨Mu + Mv, fun y => le_trans (abs_sub _ _) (add_le_add (hMu y) (hMv y))⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  have hint := frozenEllipticDerivKernel_mul_integrable hdiff_cunif x
  have habs_cunif : IsCUnifBdd (fun y => |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    refine ⟨hdiff_cunif.1.abs, ?_⟩
    rcases hdiff_cunif.2 with ⟨B, hB⟩
    exact ⟨B, fun y => by rw [abs_abs]; exact hB y⟩
  have henv_int :
      Integrable (fun y => Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    rcases habs_cunif.2 with ⟨B, hB⟩
    have hdom : Integrable (fun y => Real.exp (-(1:ℝ) * |x - y|) * B) := by
      have hBconst : IsCUnifBdd (fun _ : ℝ => B) :=
        ⟨continuous_const, ⟨|B|, fun _ => le_refl |B|⟩⟩
      simpa [Real.sqrt_one] using
        Psi_kernel_integrable_of_isCUnifBdd (u := fun _ : ℝ => B) (l := 1) one_pos hBconst x
    have hmeas : AEStronglyMeasurable
        (fun y => Real.exp (-|x - y|) * |(u y) ^ p.γ - (v y) ^ p.γ|) volume :=
      ((by fun_prop : Continuous fun y : ℝ =>
        Real.exp (-|x - y|)).aestronglyMeasurable).mul habs_cunif.1.aestronglyMeasurable
    refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hee : Real.exp (-|x - y|) = Real.exp (-(1:ℝ) * |x - y|) := by congr 1; ring
    rw [hee]
    have : |(u y) ^ p.γ - (v y) ^ p.γ| ≤ B := by have := hB y; rwa [abs_abs] at this
    exact mul_le_mul_of_nonneg_left this (Real.exp_nonneg _)
  calc |∫ y, frozenEllipticDerivKernel x y * ((u y) ^ p.γ - (v y) ^ p.γ)|
      = ‖∫ y, frozenEllipticDerivKernel x y * ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖frozenEllipticDerivKernel x y * ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, Real.exp (-|x - y|) * |(u y) ^ p.γ - (v y) ^ p.γ| := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun y => norm_nonneg _)
        · exact henv_int
        · refine Filter.Eventually.of_forall (fun y => ?_)
          simp only []
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (frozenEllipticDerivKernel_abs_le x y) (abs_nonneg _)
/-- The kernel envelope integrates to `2` (translation-invariant). -/
theorem exp_neg_abs_sub_integral_eq (x : ℝ) :
    ∫ y, Real.exp (-|x - y|) = 2 := by
  have hP := Psi_const (c := 1) (by norm_num) x
  unfold Psi at hP
  rw [Real.sqrt_one] at hP
  -- hP : 1 / (2*1) * ∫ y, exp(-1*|x-y|)*1 = 1
  have hsimp : (fun y : ℝ => Real.exp (-1 * |x - y|) * (1 : ℝ))
             = fun y => Real.exp (-|x - y|) := by
    funext y; rw [mul_one]; congr 1; ring
  rw [hsimp] at hP
  have : (1 : ℝ) / (2 * 1) * ∫ y, Real.exp (-|x - y|) = 1 := hP
  linarith [this]
/-- The kernel envelope `e^{-|x-y|}` is globally integrable in `y`. -/
theorem exp_neg_abs_sub_integrable (x : ℝ) :
    Integrable (fun y => Real.exp (-|x - y|)) := by
  have hconst : IsCUnifBdd (fun _ : ℝ => (1 : ℝ)) :=
    ⟨continuous_const, ⟨1, fun _ => by simp⟩⟩
  have hbase :=
    Psi_kernel_integrable_of_isCUnifBdd (u := fun _ : ℝ => (1 : ℝ)) (l := 1) one_pos hconst x
  have : (fun y : ℝ => Real.exp (-Real.sqrt 1 * |x - y|) * (1 : ℝ))
       = fun y : ℝ => Real.exp (-|x - y|) := by
    funext y; rw [Real.sqrt_one]; ring_nf
  rwa [this] at hbase
end Chemotaxis.Paper1
end
end


