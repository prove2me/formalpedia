-- Prove2me | Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
-- name    : Kyprianou_Ch10_ConditioningRepairV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-06T09:46:08.241261+00:00
-- url     : https://prove2.me/theorems/91921bc0-56c7-5c2d-aac4-4bbe606354f4
-- title:
--   Independent-clock survival conditioning and finite-time alive laws
-- statement:
--   Use an independent exponential time on the product probability space. Condition survival through that clock; include the observation time cutoff in the numerator only. Define the finite-time alive measures by the original-law Doob density, without requiring constant total mass in time.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.10 and Lemma 10.11.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch10.StageDConditioning

/-- The clock is an independent coordinate, rather than an extra assumption
on the source probability space. -/
noncomputable def expClockProduct {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : Time) : Measure (Ω × ℝ) :=
  μ.prod (expMeasure (q : ℝ))

def clockSurvival {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) : Set (Ω × ℝ) :=
  {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}

def clockObservation {Ω : Type*} (t : Time) (A : Set Ω) : Set (Ω × ℝ) :=
  {p | p.1 ∈ A ∧ (t : ℝ) < p.2}

/-- The numerator contains both the observation and the time cutoff. The
denominator is survival through the exponential clock, without the cutoff. -/
noncomputable def survivalRatio {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (x t q : Time) (A : Set Ω) : Mass :=
  conditional (expClockProduct (X.law (x : ℝ)) q)
    (clockObservation t A) (clockSurvival X)

def levyNaturalPast {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (t : Time) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω : Ω => fun s : {s : Time // s ≤ t} => X.path s.1 ω) inferInstance

/-- Alive subprobability at a fixed observation time. These measures need
not share a time-independent total mass in the strictly subcritical case. -/
noncomputable def levyAliveLawAt {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (x t : Time) : Measure Ω :=
  (X.law (x : ℝ)).withDensity (levyDensity X x t)

/-- Theorem 10.10 on the original Lévy law and a canonical independent clock. -/
def theorem10_10_source_typeV2 {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) : Prop :=
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  ∀ x : Time, 0 < x →
    (∀ q : Time, 0 < q →
      0 < (expClockProduct (X.law (x : ℝ)) q) (clockSurvival X)) ∧
    (∀ t : Time, 0 < t →
      AEMeasurable (levyDensity X x t) (X.law (x : ℝ)) ∧
      ∀ A : Set Ω, @MeasurableSet Ω (levyNaturalPast X t) A →
        Tendsto (fun q : Time => survivalRatio X x t q A)
          (nhdsWithin (0 : Time) (Ioi 0)) (nhds (levyAliveLawAt X x t A)) ∧
        levyAliveLawAt X x t A =
          ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ))

/-- Lemma 10.11 as the mass of each finite-time alive law. -/
def lemma10_11_source_typeV2 {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) : Prop :=
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  ∀ x t : Time, 0 < x → 0 < t →
    ((levyAliveLawAt X x t univ = 1) ↔ CriticalMechanism (Mechanism.psi T)) ∧
    (SubcriticalMechanism (Mechanism.psi T) → levyAliveLawAt X x t univ < 1)

end Kyprianou.Ch10.StageDConditioning


