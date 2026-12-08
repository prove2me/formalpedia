-- Prove2me | Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
-- name    : Kyprianou_Ch10_Round21Conditioning
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T03:10:03.515289+00:00
-- url     : https://prove2.me/theorems/7340286c-ce27-545e-b321-7fb2ee998b9e
-- title:
--   Time-indexed family of conditioned laws (the conditioning interface repair)
-- statement:
--   A time-indexed family of conditioned laws. The single-measure interface Conditioning.CandidateLaw carries one measure tilted : Measure Ω, and the source types of Theorem 10.12, Lemma 10.13 and Lemma 10.14 each require that one measure to be the size-biased density tilt at every time. At t = 0 the density exp(ρ t)·Y_t(ω)/x equals one almost surely, so the zero instance and a positive instance cannot both hold unless the population never changes. This structure indexes the conditioned law by time, so each time carries its own measure, and IsPopulationConditioningFamily states the size-biased density tilt at every time without contradiction. It is the interface repair for the three conditioning leaves; the diagnosis is published separately as the card Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three interface repair for the conditioning family

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

namespace Kyprianou.Ch10.Round21

/-- A time-indexed family of conditioned laws on the original sample space.

The single-measure interface `Conditioning.CandidateLaw` carries one measure
`tilted : Measure Ω`, and the source types of Theorem 10.12, Lemma 10.13 and
Lemma 10.14 each require that one measure to be the size-biased density tilt
at *every* time. At `t = 0` the density is one almost surely, so the zero
instance and a positive instance contradict each other unless the population
never changes. This structure is the repair: the conditioned law is indexed by
time, and each index carries its own measure. -/
structure ConditionedLawFamily (Ω : Type*) [MeasurableSpace Ω] where
  original : Measure Ω
  tilted : Time → Measure Ω
  original_probability : IsProbabilityMeasure original
  filtration : Time → MeasurableSpace Ω
  filtration_increases : Monotone filtration

/-- The population conditioning for the family: at every time the tilted law
is the size-biased density tilt against the original law. -/
def IsPopulationConditioningFamily {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time)
    (C : ConditionedLawFamily Ω) : Prop :=
  C.original = Y.law x ∧
  (∀ t : Time, C.filtration t = naturalPast Y t) ∧
  (∀ (t : Time) (A : Set Ω), 0 < t →
    @MeasurableSet Ω (C.filtration t) A →
    C.tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x)

end Kyprianou.Ch10.Round21


