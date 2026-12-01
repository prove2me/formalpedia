-- Prove2me | solution 1 for Loeffen2008.Full.example_densities
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:09:17.658338+00:00
-- url     : https://prove2.me/submissions/8d84cc10-ef8b-492b-b52c-b668bb5dc992

import Theorems.hex_e6.hex_91.Thm_Loeffen2008_Full_negative_power_density_completely_monotone
import Theorems.hex_5b.hex_e1.Thm_Loeffen2008_Full_negative_exponential_completely_monotone
import Theorems.hex_43.hex_78.Thm_Loeffen2008_Full_tempered_stable_density_completely_monotone
import Theorems.hex_6e.hex_56.Thm_Loeffen2008_Full_weibull_density_completely_monotone
import Theorems.hex_da.hex_66.Thm_Loeffen2008_Full_pareto_density_completely_monotone
import Theorems.hex_65.hex_fb.Thm_Loeffen2008_Full_finite_exponential_mixture_completely_monotone
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    :
    (∀ l α : ℝ, 0 < l → 0 < α → α < 2 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) x)) ∧
    (∀ l α β : ℝ, 0 < l → 0 < β → -1 ≤ α → α < 2 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) x)) ∧
    (∀ c r : ℝ, 0 < c → 0 < r → r < 1 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) x)) ∧
    (∀ α : ℝ, 0 < α →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) x)) ∧
    (∀ (m : ℕ) (A β : Fin m → ℝ), (∀ j, 0 < A j ∧ 0 < β j) →
      (∑ j, A j) = 1 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) x)) :=by
  constructor
  · intro l α hl hα hα2
    exact Loeffen2008.Full.negative_power_density_completely_monotone l α hl hα
  · constructor
    · intro l α β hl hβ hα hα2
      exact Loeffen2008.Full.tempered_stable_density_completely_monotone
        l α β hl hβ hα hα2
    · constructor
      · intro c r hc hr hr1
        exact Loeffen2008.Full.weibull_density_completely_monotone c r hc hr hr1
      · constructor
        · intro α hα
          exact Loeffen2008.Full.pareto_density_completely_monotone α hα
        · intro m A β hpos hsum
          exact Loeffen2008.Full.finite_exponential_mixture_completely_monotone
            m A β hpos hsum
