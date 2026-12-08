-- Prove2me | solution 1 for Noba2018.Periodic.discounted_capped_transition_of_shift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:15:59.696201+00:00
-- url     : https://prove2.me/submissions/e94b772b-93b9-495d-8d38-dcd21c71ac30

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_2d.hex_d3.Thm_AvramDividend_Classical_levy_uniform_capped_transition_generator_all

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem generator_translate_test
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (q a x : ℝ) :
    discountedGenerator L q (fun u => f (u-a)) (x+a) =
      discountedGenerator L q f x := by
  unfold discountedGenerator SpectrallyNegativeLevy.generator
  simp only [iteratedDeriv_comp_sub_const, deriv_comp_sub_const, add_sub_cancel_right]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [deriv_comp_sub_const]
    have h : x+a+z-a = x+z := by ring
    simp only [h,add_sub_cancel_right]

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q a R : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hR : 0 < R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hzero : ∀ u ≤ -a, f u = 0)
     :
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) R,
      |Real.exp (-(q*h)) * (∫ ω, f (min (x + L.X h.toNNReal ω) (R+1)) ∂P) -
        f x - h*(discountedGenerator L q f x)| ≤ h*ε := by
  let g := fun y : ℝ => f (y-a)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.sub contDiff_const)
  have hg0 : ∀ y ≤ 0, g y = 0 := fun y hy => hzero _ (by linarith)
  have h := AvramDividend.Classical.levy_uniform_capped_transition_generator_all L q hq a (R+a) ha (by linarith) g hg hg0
  intro ε hε
  filter_upwards [h ε hε] with t ht x hx
  have hx' : x+a ∈ Icc a (R+a) := ⟨le_add_of_nonneg_left hx.1,add_le_add_left hx.2 _⟩
  have ht' := ht (x+a) hx'
  have he (ω : Ω) : g (min (x+a+L.X t.toNNReal ω) (R+a+1)) =
      f (min (x+L.X t.toNNReal ω) (R+1)) := by
    unfold g
    congr 1
    rw [← min_sub_sub_right]
    congr 1 <;> ring
  have hInt : (∫ ω, g (min (x+a+L.X t.toNNReal ω) (R+a+1)) ∂P) =
      ∫ ω, f (min (x+L.X t.toNNReal ω) (R+1)) ∂P :=
    integral_congr_ae (ae_of_all _ he)
  change |Real.exp (-(q*t)) * (∫ ω, g (min (x+a+L.X t.toNNReal ω) (R+a+1)) ∂P) -
    g (x+a) - t*(discountedGenerator L q g (x+a))| ≤ t*ε at ht'
  rw [hInt, generator_translate_test L f q a x] at ht'
  simpa only [g,add_sub_cancel_right] using ht'
