-- Prove2me | solution 1 for Noba2018.Periodic.positiveLaplaceTailDecay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:36:33.385883+00:00
-- url     : https://prove2.me/submissions/af8c278e-5a14-4157-b7ed-ed91259fffd1

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The shifted nonnegative W''' contribution decreases with the Laplace tilt and
vanishes at infinite tilt. Only one integrable positive tilt is required. -/
theorem solution (μ : Measure ℝ) (f : ℝ → ℝ) (b θ₀ : ℝ)
    (hf : ∀ y > b, 0 ≤ f y)
    (hI : IntegrableOn (fun y => Real.exp (-θ₀*(y-b))*f y) (Ioi b) μ) :
    AntitoneOn (fun θ : ℝ => ∫ y in Ioi b, Real.exp (-θ*(y-b))*f y ∂μ) (Ici θ₀) ∧
    Tendsto (fun θ : ℝ => ∫ y in Ioi b, Real.exp (-θ*(y-b))*f y ∂μ) atTop (𝓝 0) := by
  let ν := μ.restrict (Ioi b)
  have hpos : ∀ᵐ y ∂ν, b < y := ae_restrict_mem measurableSet_Ioi
  have hm : AEMeasurable f ν := by
    have he : f = fun y => Real.exp (θ₀*(y-b))*(Real.exp (-θ₀*(y-b))*f y) := by
      funext y
      rw [← mul_assoc, ← Real.exp_add]
      simp [neg_mul]
    rw [he]
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable.aemeasurable).mul hI.aemeasurable
  have hM (θ : ℝ) : AEStronglyMeasurable (fun y => Real.exp (-θ*(y-b))*f y) ν :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable.aemeasurable).mul hm).aestronglyMeasurable
  have hle (s t y : ℝ) (hst : s ≤ t) (hy : b < y) :
      Real.exp (-t*(y-b))*f y ≤ Real.exp (-s*(y-b))*f y :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (sub_nonneg.mpr hy.le))) (hf y hy)
  have hnorm (θ : ℝ) (hθ : θ₀ ≤ θ) : ∀ᵐ y ∂ν,
      ‖Real.exp (-θ*(y-b))*f y‖ ≤ Real.exp (-θ₀*(y-b))*f y := by
    filter_upwards [hpos] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf y hy))]
    exact hle θ₀ θ y hθ hy
  have hi (θ : ℝ) (hθ : θ₀ ≤ θ) : Integrable (fun y => Real.exp (-θ*(y-b))*f y) ν :=
    hI.mono' (hM θ) (hnorm θ hθ)
  refine ⟨?_,?_⟩
  · intro s hs t ht hst
    exact integral_mono_ae (hi t ht) (hi s hs)
      (hpos.mono fun y hy => hle s t y hst hy)
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun θ : ℝ => Real.exp (-θ*(y-b))*f y) atTop (𝓝 0) := by
    filter_upwards [hpos] with y hy
    have ht : Tendsto (fun θ : ℝ => -θ*(y-b)) atTop atBot := by
      simpa only [neg_mul] using
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr hy))).congr (by intro θ; simp only [id_eq]; ring)
    simpa using (Real.tendsto_exp_atBot.comp ht).mul_const (f y)
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (F := fun (θ : ℝ) y => Real.exp (-θ*(y-b))*f y) (f := fun _ => 0)
      (fun y => Real.exp (-θ₀*(y-b))*f y) (Eventually.of_forall hM)
      ((eventually_ge_atTop θ₀).mono hnorm) hI hlim)

#print axioms solution
