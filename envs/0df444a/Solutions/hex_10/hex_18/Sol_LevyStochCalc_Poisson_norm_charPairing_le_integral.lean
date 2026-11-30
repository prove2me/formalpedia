-- Prove2me | solution 1 for LevyStochCalc.Poisson.norm_charPairing_le_integral
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:01:59.084529+00:00
-- url     : https://prove2.me/submissions/7d6c1e75-34b4-45e4-a6e2-c779783840ca

import Definitions.hex_37.hex_6b.Def_SourceProof_fa562cfc0723c347e386ef13

import Definitions.hex_e1.hex_9c.Def_LevyStochCalc_Poisson_CharacterGronwall_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The pairing with the characters satisfies a Grönwall inequality

For a square-integrable weight of mean zero orthogonal to every compensated integral over the
horizon, the pairing `u(t) = 𝔼[r · χ_t]` with the character of the window counts up to `t` is a
window integral of the marks times the pairings at earlier times. Its norm is therefore bounded by
`2 ν(A)` times its own running integral, and it is a bounded measurable function of the time.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Pairing

end Pairing

section Bound

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T) {r : Ω → ℝ} (hr2 : MemLp r 2 P)
    (hr0 : ∫ ω, r ω ∂P = 0)
    (hperp : ∀ G : Compensated.MarkedHorizonIntegrand P ν ℱ T,
      ∫ ω, r ω * G.integral N hℱ ω ∂P = 0)
    (w : ι → ℝ) {Bfam : ι → Set (ℝ × E)} (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E}
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A)
    (hAne : A.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖charPairing N w Bfam r t‖
      ≤ 2 * (ν A).toReal * ∫ s in (0 : ℝ)..t, ‖charPairing N w Bfam r s‖ := by
  first
  | exact Prove2MeSourceProof.h_fa562cfc0723c347e386ef13
  | apply Prove2MeSourceProof.h_fa562cfc0723c347e386ef13 <;> assumption

