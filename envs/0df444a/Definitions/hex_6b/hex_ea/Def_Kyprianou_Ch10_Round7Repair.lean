-- Prove2me | Definitions.hex_6b.hex_ea.Def_Kyprianou_Ch10_Round7Repair
-- name    : Kyprianou_Ch10_Round7Repair
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T11:57:51.921705+00:00
-- url     : https://prove2.me/theorems/6bea24a5-749b-57a3-8749-dd2db00f17b1
-- title:
--   Round seven guarded repair of the two refuted Chapter 10 corollaries
-- statement:
--   The two Chapter 10 corollary obligations that the platform refutes with Proved counterexamples, restated with the minimal guard that removes each defect class: a continuous scale representative for 10.8 and a positive-time total-progeny clock for 10.9.
-- source:
--   Kyprianou (2006), Chapter 10; round seven guarded repair of the two refuted corollaries

import Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Classical
-- Round seven repair module: the two Chapter 10 obligations that the platform's
-- Proved counterexamples refute, restated with the minimal guard that removes the
-- defect class each counterexample names. The published `certCorollary10_8` and
-- `certCorollary10_9` are refuted by `originalBoundedSupremumScaleCounterexample`
-- and `originalTotalProgenyAtZeroCounterexample`; a repaired goal must not import
-- them. The repairs are one-token diffs against the published source types:
--   10.8: the scale function is fixed only up to almost-everywhere equality, so
--         the ratio `W (a - x) / W a` depends on the representative; the repair
--         adds the continuity hypothesis the published V2 repair already uses for
--         the lower-exit family.
--   10.9: the finite-stop total-progeny integral runs over negative physical
--         times; the repair restricts it to positive physical times.
-- The opens below mirror the published layer, whose compiled card preambles
-- carried them.
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD

namespace Kyprianou.Ch10.StageD

/-- Repaired sibling of Corollary 10.8: distribution of the bounded supremum, the
global finite supremum probability and its non-supercritical classification. The
published statement is refuted by the Proved theorem
`originalBoundedSupremumScaleCounterexample`: `IsScaleFunction` pins the scale
function only up to almost-everywhere equality, while the claimed ratio reads it
pointwise, so a singleton edit of `W` breaks the identity. The repair adds the
continuity hypothesis that the published V2 repair already uses for the
lower-exit family. -/
def corollary10_8_source_type_repaired {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) : Prop :=
  HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
  (∀ (x a : Time), 0 < x → x ≤ a →
    ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
      (Y.law x {ω | populationSup Y ω ≤ (a : Mass)}).toReal =
        W (a - x) / W a) ∧
  (∀ x : Time, 0 < x →
    Y.law x {ω | populationSup Y ω < ⊤} =
      Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
  ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
    ¬ SupercriticalMechanism (Mechanism.psi T))


/-- Population time until an extended stopping time, restricted to positive
physical times. The published `progenyUntil` integrates over `Set.Iio stop.toReal`,
which contains every negative real time; the nonnegative-time coercion reads the
positive initial mass there, so the integral is infinite whenever the initial mass
is positive. The one interval difference against `Set.Iio stop.toReal` names the
defect class exactly, and matches the stopped-progeny clock that the published V3
repair module already uses. -/
noncomputable def positiveProgenyUntil {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (ω : Ω) (stop : Mass) : Mass :=
  if stop = ⊤ then Progeny.total Y.process ω
  else ∫⁻ s in Set.Ico (0 : ℝ) stop.toReal,
    Y.process (Real.toNNReal s) ω ∂ (volume : Measure ℝ)

/-- Discounted total progeny over the positive-time clock. -/
noncomputable def discountedProgenyRepaired {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (q : Time) (ω : Ω) (stop : Mass) : Mass :=
  extendedProgenyLaplace q (positiveProgenyUntil Y ω stop)

/-- Repaired sibling of Corollary 10.9: total progeny transform for every q >= 0,
including 0, over the positive-time total progeny. The published statement is
refuted by the Proved theorem `originalTotalProgenyAtZeroCounterexample`: the
finite-stop total-progeny integral runs over every negative physical time, where
the nonnegative-time coercion reads the positive initial mass, so the integral is
infinite. The repair restricts the integral to positive physical times. -/
def corollary10_9_source_type_repaired {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) : Prop :=
  HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
  ∀ (x q : Time), 0 < x →
    (∫⁻ ω, discountedProgenyRepaired Y q ω (extinction Y ω) ∂ Y.law x) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))

end Kyprianou.Ch10.StageD


namespace Kyprianou.Ch10.Round7

/-- Certificate interface for the repaired Corollary 10.8 obligation (card
    `child_certcorollary10_8_repaired`). -/
def certCorollary10_8_repaired : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      StageD.corollary10_8_source_type_repaired Y T

/-- Certificate interface for the repaired Corollary 10.9 obligation (card
    `child_certcorollary10_9_repaired`). -/
def certCorollary10_9_repaired : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      StageD.corollary10_9_source_type_repaired Y T

/-- The sixteen obligations of the repaired chapter main theorem, second revision.
    The published revision imported `certCorollary10_8` and `certCorollary10_9`,
    both of which the platform refutes with a Proved counterexample, so it could
    never resolve. The two refuted conjuncts are replaced here by their guarded
    siblings. -/
def chapterTenMainResultsRepairedV2 : Prop :=
  Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_7_v2 ∧
  Kyprianou.Ch10.Round7.certCorollary10_8_repaired ∧
  Kyprianou.Ch10.Round7.certCorollary10_9_repaired ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_12 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3

end Kyprianou.Ch10.Round7


