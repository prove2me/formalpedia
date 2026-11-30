-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_upper_strip_smooth_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:18:01.119819+00:00
-- url     : https://prove2.me/submissions/2697191a-2c8a-4be8-946a-58961721febd

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_51.hex_f8.Thm_AvramDividend_Classical_avram_locmoll_normalised_kernel
import Theorems.hex_cc.hex_3b.Thm_AvramDividend_Classical_avram_locmoll_convolution_regularisation
import Theorems.hex_71.hex_76.Thm_AvramDividend_Classical_avram_locmoll_generator_convolution_upper_strip
import Theorems.hex_a6.hex_7e.Thm_AvramDividend_Classical_avram_locmoll_restricted_secant_convolution
import Theorems.hex_e9.hex_cc.Thm_AvramDividend_Classical_avram_locmoll_lower_strip_dividend_loss
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Smooth the HJB inequalities and sandwich by translations of the original candidate. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (V : ℝ → ℝ) (b K : ℝ) (hK : 0 ≤ K)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hVsec : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v-u ≤ V v-V u)
    (hw_smooth : ContDiffOn ℝ 2 V (Ioi 0))
    (hw_gen : ∀ y : ℝ, 0 < y → X.generator V y-q*V y ≤ if y ≤ b then 0 else K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ 2 g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y ≤ 0, g y = 0) ∧
      (∀ y, δ ≤ y → 1 ≤ deriv g y) ∧
      (∀ y, δ ≤ y → X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ if y ≤ b then 0 else K) ∧
      (∀ a b : ℝ, δ ≤ b → b ≤ a → a - b ≤ g a - g b) ∧
      (∀ a b : ℝ, 0 ≤ b → b ≤ a → a - b ≤ g a - g b + δ) ∧
      (∀ y : ℝ, V (y - δ) ≤ g y ∧ g y ≤ V y) := by
  have hsm : ContDiffOn ℝ 2 V {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ⊤} := by
    exact hw_smooth.mono (fun y hy => hy.1)
  obtain ⟨ρ,hρI,hρnorm,hρpos,hρsupport,hρsmooth,hρcompact⟩ :=
    avram_locmoll_normalised_kernel δ hδ
  obtain ⟨hI,hg,hmono,hnonneg,hzero,hgradg,hle⟩ :=
    avram_locmoll_convolution_regularisation V ρ δ hδ
      hVmono hVnonneg hVzero hVsec hρI hρnorm hρpos hρsupport hρsmooth hρcompact
  let g : ℝ → ℝ := fun y => ∫ r, ρ r * V (y-r)
  have hGen : ∀ y : ℝ, δ ≤ y →
      X.GeneratorIntegrable g y ∧ X.generator g y-q*g y≤ (if y ≤ b then 0 else K) := by
    intro y hy
    exact avram_locmoll_generator_convolution_upper_strip X q V V ρ ⊤ (by simp)
      δ hδ hsm b K hK (fun y hy _ => hw_gen y hy) (fun _ _ => rfl) hVmono hVnonneg hVzero
      hρI hρnorm hρpos hρsupport hρsmooth hρcompact hI hg y hy le_top
  have hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a → a-b ≤ g a-g b := by
    intro a b hb hba
    have ht : 2*(δ/3) ≤ b := by linarith
    exact avram_locmoll_restricted_secant_convolution volume ρ V (δ/3) b a a
      (by positivity) ht hba le_rfl hρI hρnorm hρpos hρsupport
      (fun u v hu huv _ => hVsec u v hu huv) (hI b) (hI a)
  have hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a-b ≤ g a-g b+δ :=
    fun a b hb hba => avram_locmoll_lower_strip_dividend_loss g δ hδ.le hmono
      (fun a b ha hab => hSec b a ha hab) a b hb hba
  refine ⟨g,hg,hnonneg,hzero,hgradg,hGen,hSec,hLoss,?_⟩
  intro y
  refine ⟨?_,?_⟩
  · have hcomp : ∀ᵐ r ∂volume, ρ r * V (y-δ) ≤ ρ r * V (y-r) := by
      filter_upwards [hρpos,hρsupport] with r hr hs
      by_cases h : ρ r = 0
      · simp [h]
      · have hr' := (hs h).2
        exact mul_le_mul_of_nonneg_left (hVmono (by linarith)) hr
    have hh := integral_mono_ae (hρI.mul_const (V (y-δ))) (hI y) hcomp
    rw [integral_mul_const,hρnorm,one_mul] at hh
    simpa only [g] using hh
  · simpa only [g] using hle y
