-- Prove2me | solution 1 for LevyStochCalc.Poisson.SimpleProfile.stepIntegral_ae_eq_integral_sub
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:22:53.328134+00:00
-- url     : https://prove2.me/submissions/3bd9952a-802a-4465-9b2f-e89930ac7f57

import Definitions.hex_2a.hex_92.Def_SourceProof_590c988163634556081c71db

import Definitions.hex_2d.hex_48.Def_LevyStochCalc_Poisson_CompensatedProfileRaw_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The compensated integral of an integrable mark profile is pathwise

Let `N` be a Poisson random measure on `[0, ∞) × E` with `σ`-finite intensity `ν`, possibly
`ν(E) = ∞`, and let `f ∈ L¹(ν) ∩ L²(ν)` be a deterministic mark profile. Over a step `(a, b]`,
`0 ≤ a ≤ b`, almost surely `f` is integrable on `(a, b] × E` against `N(ω)` and the compensated
integral of `f` is the raw integral minus its compensator:

  `∫_E f(e) ΔÑ(de) = ∫_{(a, b] × E} f(e) N(ω)(ds, de) − (b − a) ∫_E f dν`.

The mean measure of `N` is its reference intensity (Campbell's formula), so the raw integral of
`|f|` over the step has mean `(b − a) ‖f‖_{L¹(ν)}`. At a simple profile the identity is the
definition of the compensated step integral. Simple functions converging to `f` both in `L¹(ν)`
and in `L²(ν)` then carry the identity to `f`: the compensated integrals converge in `L²(P)` and
the raw integrals minus their compensators converge in `L¹(P)`.

## Main statements

* `LevyStochCalc.Poisson.PoissonRandomMeasure.bind_N` — the mean measure of a Poisson random
  measure is its reference intensity.
* `LevyStochCalc.Poisson.PoissonRandomMeasure.lintegral_lintegral_N` — Campbell's formula.
* `LevyStochCalc.Poisson.PoissonRandomMeasure.ae_integrableOn_cell` — an integrable mark profile
  is almost surely integrable on a step times the mark space.
* `LevyStochCalc.Poisson.compensatedProfile_ae_eq_integral_sub` — the compensated integral of a
  mark profile in `L¹(ν) ∩ L²(ν)` is the raw integral minus its compensator.
* `LevyStochCalc.Poisson.compensatedProfileRepr_ae_eq_integral_sub` — the same for the
  representative of the compensated integral for a sub-σ-algebra.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-! ### The mean measure -/

namespace PoissonRandomMeasure

variable (N : PoissonRandomMeasure P ν)

end PoissonRandomMeasure

/-! ### Simple profiles -/

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (G : SimpleProfile E ν) {a : ℝ} (ha : 0 ≤ a) {b : ℝ} (hab : a ≤ b) :
    G.stepIntegral N a b =ᵐ[P] fun ω =>
      (∫ q in Set.Ioc a b ×ˢ Set.univ, G.toFun q.2 ∂(N.N ω)) - (b - a) * ∫ e, G.toFun e ∂ν := by
  first
  | exact Prove2MeSourceProof.h_590c988163634556081c71db
  | apply Prove2MeSourceProof.h_590c988163634556081c71db <;> assumption

