-- Prove2me | solution 1 for LevyStochCalc.Poisson.ae_forall_exp_windowSum_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:37:47.783326+00:00
-- url     : https://prove2.me/submissions/e26b8a05-a336-456f-a1a2-6d04c920e8b3

import Definitions.hex_41.hex_6d.Def_SourceProof_cd97c574c267ae721fae7a6a

import Definitions.hex_21.hex_54.Def_LevyStochCalc_Poisson_ChainRule_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The jump chain rule for a Poisson random measure

A product over a finite set whose factors are ordered by a key telescopes: the product minus one
is the sum, over the factors, of the product of the earlier ones times the increment of that
factor. On a set of finite reference intensity a Poisson random measure is a finite sum of unit
masses at distinct times, so the exponential of an integral against it obeys that telescoping,
which is the chain rule the exponential family needs.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

section Telescope

variable {α : Type*} [DecidableEq α] {K : Type*} [LinearOrder K] {M : Type*} [CommRing M]

end Telescope

section Pathwise

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

theorem _root_.solution (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)}
    (hB : MeasurableSet B) (hfin : referenceIntensity ν B ≠ ⊤) (h : ℝ × E → ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ,
      (Complex.exp (Complex.I * (windowSum N B h T ω : ℂ)) - 1
        = ∫ p in B ∩ Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
            Complex.exp (Complex.I * (windowSumStrict N B h p.1 ω : ℂ))
              * (Complex.exp (Complex.I * (h p : ℂ)) - 1) ∂(N.N ω))
      ∧ (Complex.exp (Complex.I * (windowSumStrict N B h T ω : ℂ)) - 1
        = ∫ p in B ∩ Set.Ioo (0 : ℝ) T ×ˢ Set.univ,
            Complex.exp (Complex.I * (windowSumStrict N B h p.1 ω : ℂ))
              * (Complex.exp (Complex.I * (h p : ℂ)) - 1) ∂(N.N ω)) := by
  first
  | exact Prove2MeSourceProof.h_cd97c574c267ae721fae7a6a
  | apply Prove2MeSourceProof.h_cd97c574c267ae721fae7a6a <;> assumption

