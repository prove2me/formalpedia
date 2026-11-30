-- Prove2me | solution 1 for LevyStochCalc.Poisson.ae_forall_charStrict_re_im_sub
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:03:37.187775+00:00
-- url     : https://prove2.me/submissions/693d24f4-76da-4890-a1d5-692be044f25d

import Definitions.hex_a0.hex_b5.Def_SourceProof_b2f62c96bf5d0e1e1ceca423

import Definitions.hex_62.hex_af.Def_LevyStochCalc_Poisson_CharacterStrict_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The character of a window family as a pure-jump process

For a finite family of window sets inside `(a, b] × A`, the real and imaginary parts of the
character `charAt` of the counts up to `s` are bounded by one, are measurable at time `s` for a
Poisson filtration, and, outside one null set, satisfy at every time the jump identity
`Y s = Y a + ∫_{(a, s] × A} g dN` whose weight `g` is the corresponding part of
`exp (i · windowSumStrict) (exp (i · mark) − 1)`, bounded by two. This is the shape the product
rule for a continuous Itô process and a pure-jump process asks for.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Jump

section Predictable

variable (N : PoissonRandomMeasure P ν) (w : ι → ℝ) {Bfam : ι → Set (ℝ × E)}
  (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
  {T : ℝ} (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A)

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

include hBm hA hAν hBsub in

theorem _root_.solution (hℱ : IsPoissonFiltration N ℱ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ,
      ((charStrict N w Bfam s ω).re = (charAt N w Bfam 0 ω).re
          + ∫ q in (Set.Ioc (0 : ℝ) T ×ˢ A) ∩ Set.Ioo (0 : ℝ) s ×ˢ Set.univ,
              charRe N w Bfam A T ω q.1 q.2 ∂(N.N ω))
        ∧ ((charStrict N w Bfam s ω).im = (charAt N w Bfam 0 ω).im
          + ∫ q in (Set.Ioc (0 : ℝ) T ×ˢ A) ∩ Set.Ioo (0 : ℝ) s ×ˢ Set.univ,
              charIm N w Bfam A T ω q.1 q.2 ∂(N.N ω)) := by
  first
  | exact Prove2MeSourceProof.h_b2f62c96bf5d0e1e1ceca423
  | apply Prove2MeSourceProof.h_b2f62c96bf5d0e1e1ceca423 <;> assumption

