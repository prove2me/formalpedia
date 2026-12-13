-- Prove2me | solution 1 for ElliottHalberstam.fourier_perronFun
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:19.831618+00:00
-- url     : https://prove2.me/submissions/a538921e-ff5f-4f6c-b5e8-421e95cba38d

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

section
open MeasureTheory Complex Real Set Filter FourierTransform

namespace ElliottHalberstam

theorem perronFun_eq_indicator (c : ℝ) :
    perronFun c = Set.indicator (Ici (0 : ℝ))
      (fun v : ℝ ↦ cexp (-(c : ℂ) * v) - cexp (-((c : ℂ) + 1) * v)) := by
  funext v
  simp [perronFun, Set.indicator]

theorem add_mul_I_ne_zero {c : ℝ} (hc : 0 < c) (ξ : ℝ) : (c : ℂ) + 2 * π * ξ * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

end ElliottHalberstam
end

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam
theorem solution {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (perronFun c) ξ = perronKernel c ξ := by
  have h1 := add_mul_I_ne_zero hc ξ
  have h2 : (c : ℂ) + 1 + 2 * π * ξ * I ≠ 0 := by
    have := add_mul_I_ne_zero (show (0 : ℝ) < c + 1 by linarith) ξ
    push_cast at this; exact this
  set a₁ : ℂ := -((c : ℂ) + 2 * π * ξ * I) with ha₁
  set a₂ : ℂ := -((c : ℂ) + 1 + 2 * π * ξ * I) with ha₂
  have ha₁re : a₁.re < 0 := by simp [ha₁]; linarith
  have ha₂re : a₂.re < 0 := by simp [ha₂]; linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint : ∀ v : ℝ, cexp (↑(-2 * π * v * ξ) * I) • perronFun c v
      = Set.indicator (Ici (0 : ℝ)) (fun v : ℝ ↦ cexp (a₁ * v) - cexp (a₂ * v)) v := by
    intro v
    rw [perronFun_eq_indicator]
    by_cases hv : v ∈ Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_sub, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2 <;> · (first | rw [ha₁] | rw [ha₂]); push_cast; ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  simp_rw [hint]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_sub (integrableOn_exp_mul_complex_Ioi ha₁re 0)
      (integrableOn_exp_mul_complex_Ioi ha₂re 0),
    integral_exp_mul_complex_Ioi ha₁re, integral_exp_mul_complex_Ioi ha₂re]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, perronKernel]
  rw [ha₁, ha₂]
  field_simp
  ring
