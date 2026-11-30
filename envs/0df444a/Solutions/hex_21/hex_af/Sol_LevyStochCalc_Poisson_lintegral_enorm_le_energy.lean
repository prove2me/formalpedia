-- Prove2me | solution 1 for LevyStochCalc.Poisson.lintegral_enorm_le_energy
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:37:22.322875+00:00
-- url     : https://prove2.me/submissions/f7d4846a-95be-48ec-b6f9-4bbc7640ba2f

import Definitions.hex_10.hex_0a.Def_SourceProof_cee30bfb9b70a700a473aa9b

import Definitions.hex_3a.hex_44.Def_LevyStochCalc_Poisson_CompensatorL1_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# From energy to the mean pathwise integral

The compensator identity turns the mean of the absolute integral against the random measure into
the mean against the reference intensity, and on a window of finite intensity the latter is
controlled by the energy through the comparison of `L¹` with `L²`. So an energy-null sequence of
predictable marked integrands has pathwise compensated integrals tending to zero in mean.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section Bound

variable {A : Set E} {T : ℝ}

omit [SigmaFinite ν] in

theorem _root_.solution (hRfin : referenceIntensity ν (Set.Ioc (0 : ℝ) T ×ˢ A) ≠ ⊤)
    {η : Ω → ℝ → E → ℝ} (hη : Measurable fun p : Ω × ℝ × E => η p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ A, ‖η ω q.1 q.2‖ₑ ∂(referenceIntensity ν) ∂P
      ≤ (∫⁻ ω, ∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ A,
            ‖η ω q.1 q.2‖ₑ ^ 2 ∂(referenceIntensity ν) ∂P) ^ (2 : ℝ)⁻¹
        * referenceIntensity ν (Set.Ioc (0 : ℝ) T ×ˢ A) ^ (2 : ℝ)⁻¹ := by
  first
  | exact Prove2MeSourceProof.h_cee30bfb9b70a700a473aa9b
  | apply Prove2MeSourceProof.h_cee30bfb9b70a700a473aa9b <;> assumption

