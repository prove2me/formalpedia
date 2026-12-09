-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.localGeneratorPowerEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:46:54.913806+00:00
-- url     : https://prove2.me/submissions/773dff7e-d454-4c15-b949-f280bec2e237

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

/-- Uniform compensated increment from a first-derivative bound. This is
the near-jump envelope in the bounded-variation branch. -/
private theorem first_order_taylor_bound_on_interval
    (f : ℝ → ℝ) (a b M x z : ℝ) (hx : x ∈ Icc a b) (hxz : x+z ∈ Icc a b)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y)
    (hM : ∀ y ∈ Icc a b, ‖deriv f y‖ ≤ M) :
    ‖f (x+z)-f x-deriv f x*z‖ ≤ 2*M*‖z‖ := by
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd hM hx hxz
  rw [add_sub_cancel_left] at H
  calc
    ‖f (x+z)-f x-deriv f x*z‖ ≤ ‖f (x+z)-f x‖+‖deriv f x*z‖ := norm_sub_le _ _
    _ ≤ M*‖z‖+M*‖z‖ := by
      rw [norm_mul]
      exact add_le_add H (mul_le_mul_of_nonneg_right (hM _ hx) (norm_nonneg _))
    _ = _ := by ring

/-- Uniform compensated increment from a second-derivative bound. This is
the quadratic near-jump envelope when the small jumps have infinite total
variation. It uses two mean-value bounds rather than a Taylor remainder
variance assumption. -/
private theorem second_order_taylor_bound_on_interval
    (f : ℝ → ℝ) (a b M x z : ℝ) (hx : x ∈ Icc a b) (hxz : x+z ∈ Icc a b)
    (hz : z ≤ 0) (hM0 : 0 ≤ M)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y)
    (hdd : ∀ y ∈ Icc a b, DifferentiableAt ℝ (deriv f) y)
    (hM : ∀ y ∈ Icc a b, ‖deriv (deriv f) y‖ ≤ M) :
    ‖f (x+z)-f x-deriv f x*z‖ ≤ M*‖z‖^2 := by
  let g := fun y : ℝ => f y-deriv f x*y
  have hsub : Icc (x+z) x ⊆ Icc a b :=
    fun y hy => ⟨hxz.1.trans hy.1,hy.2.trans hx.2⟩
  have hg (y : ℝ) (hy : y ∈ Icc (x+z) x) :
      HasDerivAt g (deriv f y-deriv f x) y := by
    have hlin : HasDerivAt (fun z : ℝ => deriv f x*z) (deriv f x) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (deriv f x)
    exact (hd y (hsub hy)).hasDerivAt.sub hlin
  have hb (y : ℝ) (hy : y ∈ Icc (x+z) x) : ‖deriv f y-deriv f x‖ ≤ M*‖z‖ := by
    have H := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdd hM hx (hsub hy)
    apply H.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hz,
      abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]
  have hx' : x ∈ Icc (x+z) x := ⟨by linarith,le_rfl⟩
  have hxz' : x+z ∈ Icc (x+z) x := ⟨le_rfl,by linarith⟩
  have H := (convex_Icc (x+z) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hg y hy).hasDerivWithinAt) hb hx' hxz'
  have he : g (x+z)-g x = f (x+z)-f x-deriv f x*z := by unfold g; ring
  rw [he,add_sub_cancel_left] at H
  simpa only [pow_two,mul_assoc] using H

/-- Patch a near-zero power estimate and a bounded tail into one
integrable truncated-power profile. -/
private theorem truncated_power_bound_from_near_and_far
    (J : ℝ → ℝ → ℝ) (A : Set ℝ) (d M N : ℝ) (k : ℕ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hNear : ∀ x ∈ A, ∀ z ∈ Ioo (-d) 0, ‖J x z‖ ≤ M*|z|^k)
    (hFar : ∀ x ∈ A, ∀ z ≤ -d, ‖J x z‖ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, ∀ z < 0, ‖J x z‖ ≤ C*min 1 (|z|^k) := by
  let C := max M (N/d^k)
  refine ⟨C,hM.trans (le_max_left _ _),?_⟩
  intro x hx z hz
  have ha : |z| = -z := abs_of_neg hz
  have hp : 0 < d^k := pow_pos hd _
  by_cases hn : -d < z
  · have H : |z| ≤ 1 := by rw [ha]; linarith
    have H' : |z|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) H
    rw [min_eq_right H']
    exact (hNear x hx z ⟨hn,hz⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  · have H : d ≤ |z| := by rw [ha]; linarith [le_of_not_gt hn]
    have H' : d^k ≤ min 1 (|z|^k) :=
      le_min (pow_le_one₀ hd.le hd1) (pow_le_pow_left₀ hd.le H _)
    apply (hFar x hx z (le_of_not_gt hn)).trans
    calc
      N = (N/d^k)*(d^k) := by rw [div_mul_cancel₀ _ hp.ne']
      _ ≤ C*(d^k) := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      _ ≤ C*min 1 (|z|^k) := mul_le_mul_of_nonneg_left H' (hM.trans (le_max_left _ _))

theorem solution (f : ℝ → ℝ) (l u δ M N K : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ)
    (hk : k = 1 ∨ k = 2) (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hD : ∀ y ∈ Icc (l-δ) u, DifferentiableAt ℝ f y)
    (hD₁ : ∀ y ∈ Icc (l-δ) u, ‖deriv f y‖ ≤ M)
    (hD₂ : k = 2 → ∀ y ∈ Icc (l-δ) u, DifferentiableAt ℝ (deriv f) y)
    (hK₂ : k = 2 → ∀ y ∈ Icc (l-δ) u, ‖deriv (deriv f) y‖ ≤ K)
    (hF : ∀ y ≤ u, ‖f y‖ ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc l u, ∀ z < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand f x z‖ ≤ B * min 1 (|z|^k) := by
  let J := SpectrallyNegativeLevy.generatorIntegrand f
  apply truncated_power_bound_from_near_and_far J (Icc l u) δ (max (2*M) K) (2*N+M)
    k hδ hδ' (le_trans hK (le_max_right _ _)) (by positivity)
  · intro x hx z hz
    have H (v : ℝ) (hv : v ∈ Icc l u) : v ∈ Icc (l-δ) u := ⟨by linarith [hv.1],hv.2⟩
    have hxz : x+z ∈ Icc (l-δ) u := ⟨by linarith [hx.1,hz.1],by linarith [hx.2,hz.2]⟩
    have hInd : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    simp only [J,SpectrallyNegativeLevy.generatorIntegrand,indicator_of_mem hInd,Pi.one_apply,mul_one]
    rcases hk with h|h
    · have hB := first_order_taylor_bound_on_interval f (l-δ) u M x z (H _ hx) hxz hD hD₁
      rw [h,pow_one,← Real.norm_eq_abs]
      exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hB := second_order_taylor_bound_on_interval f (l-δ) u K x z (H _ hx) hxz hz.2.le hK hD (hD₂ h) (hK₂ h)
      rw [h,← Real.norm_eq_abs]
      exact hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · intro x hx z hz
    have H : x ∈ Icc (l-δ) u := ⟨by linarith [hx.1],hx.2⟩
    have hz' : z ≤ 0 := by linarith
    have hxz : x+z ≤ u := by linarith [hx.2]
    have hF' := hF _ hxz
    have hFx := hF _ hx.2
    have hP : ‖deriv f x*z*(Ioo (-1:ℝ) 1).indicator 1 z‖ ≤ M := by
      by_cases h : z ∈ Ioo (-1:ℝ) 1
      · rw [indicator_of_mem h,Pi.one_apply,mul_one,norm_mul]
        have hzb : ‖z‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonpos hz']; linarith [h.1]
        exact (mul_le_mul (hD₁ x H) hzb (norm_nonneg _) hM).trans_eq (mul_one _)
      · rw [indicator_of_notMem h,mul_zero,norm_zero]
        exact hM
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    calc
      _ ≤ ‖f (x+z)-f x‖+‖deriv f x*z*(Ioo (-1:ℝ) 1).indicator 1 z‖ := norm_sub_le _ _
      _ ≤ ‖f (x+z)‖+‖f x‖+M := add_le_add (norm_sub_le _ _) hP
      _ ≤ _ := by linarith
