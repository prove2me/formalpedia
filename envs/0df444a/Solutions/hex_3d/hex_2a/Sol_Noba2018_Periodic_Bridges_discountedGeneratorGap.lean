-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorGap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:49:08.545129+00:00
-- url     : https://prove2.me/submissions/7cca5be7-3c3f-4036-b766-26ade170f38b

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (f g : ℝ → ℝ)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x)
    (hD : deriv f x = deriv g x) (hDD : iteratedDeriv 2 f x ≤ iteratedDeriv 2 g x)
    (h0 : 0 ≤ f x-g x) (hgap : ∀ z ≤ x, f z-g z ≤ f x-g x) :
    L.generator f x-q*f x ≤ L.generator g x-q*g x := by
  have H := setIntegral_mono_on hf hg measurableSet_Iio (fun z hz => by
    have hz' : z < 0 := hz
    dsimp [SpectrallyNegativeLevy.generatorIntegrand]
    rw [hD]
    have he := hgap (x+z) (by linarith)
    linarith)
  have hσ : 0 ≤ L.σ^2/2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hDD hσ
  have hqv := mul_le_mul_of_nonneg_left (sub_nonneg.mp h0) hq
  unfold SpectrallyNegativeLevy.generator
  rw [hD]
  linarith
