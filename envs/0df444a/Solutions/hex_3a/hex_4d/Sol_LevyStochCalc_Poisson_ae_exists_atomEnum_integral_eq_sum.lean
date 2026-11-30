-- Prove2me | solution 1 for LevyStochCalc.Poisson.ae_exists_atomEnum_integral_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:10:45.827229+00:00
-- url     : https://prove2.me/submissions/329e7843-c277-4ba7-bdc8-1c5d914d169e

import Definitions.hex_d2.hex_ba.Def_SourceProof_2d73a2b6df3c10b500c2eec5

import Definitions.hex_e2.hex_b0.Def_LevyStochCalc_Ito_JumpSumIdentity_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The jump sum of a finite-activity window

On a window `(0, T] × A` of finite intensity a Poisson random measure is almost surely a finite
sum of Dirac masses. Integer-valuedness makes each of those masses a natural number and
time-simplicity caps it at one, so the integral of a function against the random measure over the
window is the plain sum of the function's values over a finite set of window points carrying
pairwise distinct times. Those times are exactly the arrival times of the mark set inside the
window, so the sum is indexed by the strictly monotone enumeration of the arrival times, each
paired with the unique mark carried at that time.

Chaining that identity with `LevyStochCalc.Poisson.Compensated.stochasticIntegral_ae_eq_pathwise`
writes the jump sum of a predictable integrand `φ` as the Itô–Lévy integral of `φ` plus the
integral of `φ` itself against the reference intensity. That second term is not the compensator
drift of the Itô–Lévy formula: the latter integrates `u (x + γ e) - u x - ∑ i, γ i e * ∂ i u x`,
which differs from `φ = u (x + γ e) - u x` by the first-order term `∑ i, γ i e * ∂ i u x`.

## Main statements

* `LevyStochCalc.Poisson.exists_atomFinset_integral_eq_sum` — the integral over a window whose
  restricted measure is integer-valued and time-simple is a plain finite sum over window points.
* `LevyStochCalc.Poisson.ae_exists_atomEnum_integral_eq_sum` — almost surely that sum is indexed
  by the strictly monotone enumeration of the arrival times in the window.
* `LevyStochCalc.Poisson.ae_exists_atomEnum_sum_eq_stochasticIntegral_add` — almost surely the
  jump sum of a predictable integrand is its Itô–Lévy integral plus its integral against the
  reference intensity.

## References

* Applebaum, *Lévy Processes and Stochastic Calculus*, 2009, §2.3, §4.4.
* Ikeda–Watanabe, *SDEs and Diffusion Processes*, 1989, §II.3.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section AtomMass

variable [MeasurableSingletonClass E] (N : PoissonRandomMeasure.{u, v, w} P ν) (A : Set E)

end AtomMass

section AtomFinset

variable [MeasurableSingletonClass E] (N : PoissonRandomMeasure.{u, v, w} P ν) (A : Set E)

end AtomFinset

section Enumeration

end Enumeration

section AlmostEverywhere

variable [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  (N : PoissonRandomMeasure.{u, v, w} P ν) (A : Set E)

theorem _root_.solution (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) (T : ℝ) :
    ∀ᵐ ω ∂P, ∃ (k : ℕ) (θ : Fin k → ℝ) (ε : Fin k → E), StrictMono θ ∧
      Set.range θ = {u : ℝ | ∃ i : ℕ, jumpTime N A i ω = (u : WithTop ℝ) ∧ 0 < u ∧ u ≤ T} ∧
      (∀ i, θ i ∈ Set.Ioc (0 : ℝ) T ∧ ε i ∈ A) ∧
      ∀ g : ℝ × E → ℝ,
        ∫ p in Set.Ioc (0 : ℝ) T ×ˢ A, g p ∂(N.N ω) = ∑ i : Fin k, g (θ i, ε i) := by
  first
  | exact Prove2MeSourceProof.h_2d73a2b6df3c10b500c2eec5
  | apply Prove2MeSourceProof.h_2d73a2b6df3c10b500c2eec5 <;> assumption

