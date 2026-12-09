-- Prove2me | solution 1 for Noba2021.Bridges.scaledBVLawMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:17:15.181246+00:00
-- url     : https://prove2.me/submissions/60455251-2e3b-4c1c-9402-e37826c11a1b

import Theorems.hex_d3.hex_25.Thm_Noba2021_Bridges_cosineProbabilityQuantitative
import Theorems.hex_a5.hex_e3.Thm_Noba2021_Bridges_cosineScaledLevyKernel
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite ν]
    (hν : (∫⁻ z, ENNReal.ofReal |z| ∂ν) < ⊤) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (Ψ : ℝ → ℂ), 0 < r →
      (∀ ξ, charFun μ ξ = Complex.exp (Ψ ξ)) →
      (∀ ξ, Integrable (fun z : ℝ => 1-Real.cos (ξ*(z/r))) ν ∧
        -(Ψ ξ).re = r * ∫ z, (1-Real.cos (ξ*(z/r))) ∂ν) →
      (∀ ξ, |(Ψ ξ).im| ≤ B*|ξ|) →
      (∫⁻ z, ENNReal.ofReal |z| ∂μ) ≤ C := by
  obtain ⟨c,hc,hct,hprob⟩ := Noba2021.Bridges.cosineProbabilityQuantitative
  let J := ENNReal.ofReal (5/2) * (∫⁻ z, ENNReal.ofReal |z| ∂ν)
  let K := ENNReal.ofReal (B^2/2)
  refine ⟨1+(J+K)/c,?_ ,?_⟩
  · have hJ : J < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.div_lt_top
      (ENNReal.add_lt_top.mpr ⟨hJ,ENNReal.ofReal_lt_top⟩).ne hc.ne'⟩
  · intro r μ hμ Ψ hr hchar hRe hIm
    let f (ξ z : ℝ) := ENNReal.ofReal (r*((1-Real.cos (ξ*(z/r)))/ξ^2))
    have hpt (ξ : ℝ) (hξ : ξ ∈ Ioc (0:ℝ) 1) :
        (∫⁻ z, ENNReal.ofReal ((1-Real.cos (ξ*z))/ξ^2) ∂μ) ≤
          (∫⁻ z, f ξ z ∂ν) + K := by
      have hp : 0 ≤ -(Ψ ξ).re := by
        rw [(hRe ξ).2]
        exact mul_nonneg hr.le (integral_nonneg (fun z => sub_nonneg.mpr (Real.cos_le_one _)))
      have hs := (Noba2021.Bridges.characteristicRealExponentBounds (Ψ ξ) (-(Ψ ξ).re)
        (by linarith) (by linarith)).2.2
      have him : (Ψ ξ).im^2 ≤ B^2*ξ^2 := by
        have h := hIm ξ
        rw [abs_of_pos hξ.1] at h
        have h' := mul_le_mul h h (abs_nonneg _) (mul_nonneg hB hξ.1.le)
        rw [← sq_abs]
        nlinarith
      have hh : (1-(Complex.exp (Ψ ξ)).re)/ξ^2 ≤ -(Ψ ξ).re/ξ^2 + B^2/2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hξ.1)]
        have he : (-(Ψ ξ).re/ξ^2 + B^2/2)*ξ^2 = -(Ψ ξ).re + B^2*ξ^2/2 := by
          field_simp [hξ.1.ne'] <;> ring
        rw [he]
        linarith
      rw [Noba2021.Bridges.cosineCharacteristicKernel μ ξ,hchar ξ]
      have hF : (∫⁻ z, f ξ z ∂ν) = ENNReal.ofReal (-(Ψ ξ).re/ξ^2) := by
        have hI : Integrable (fun z : ℝ => r*((1-Real.cos (ξ*(z/r)))/ξ^2)) ν :=
          ((hRe ξ).1.div_const _).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun z =>
          mul_nonneg hr.le (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)))),
          integral_const_mul,integral_div,(hRe ξ).2]
        congr 1
        ring
      rw [hF,← ENNReal.ofReal_add (div_nonneg hp (sq_nonneg _)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hh
    apply (hprob μ).trans
    gcongr
    have hhf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
    calc
      _ ≤ ∫⁻ ξ in Ioc (0:ℝ) 1, (∫⁻ z, f ξ z ∂ν) + K := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
        exact hpt ξ hξ
      _ = (∫⁻ ξ in Ioc (0:ℝ) 1, ∫⁻ z, f ξ z ∂ν) + K := by
        rw [lintegral_add_right _ measurable_const,lintegral_const, Measure.restrict_apply_univ,Real.volume_Ioc]
        simp
      _ ≤ _ := add_le_add (Noba2021.Bridges.cosineScaledLevyKernel ν r hr) le_rfl
