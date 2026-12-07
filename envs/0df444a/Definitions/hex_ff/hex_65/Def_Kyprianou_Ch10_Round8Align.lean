-- Prove2me | Definitions.hex_ff.hex_65.Def_Kyprianou_Ch10_Round8Align
-- name    : Kyprianou_Ch10_Round8Align
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T12:04:35.726879+00:00
-- url     : https://prove2.me/theorems/ff6561ad-2459-5248-80de-b0b53b0758a2
-- title:
--   Round eight alignment of the repaired goal with the published repairs
-- statement:
--   Copy-in interfaces for the published v2 repairs of Corollaries 10.8 and 10.9 and the published v3 repair of Theorem 10.7, together with the sixteen obligations of the third revision of the repaired chapter main theorem.
-- source:
--   Kyprianou (2006), Chapter 10; round seven guarded repair of the two refuted corollaries

import Definitions.hex_6b.hex_ea.Def_Kyprianou_Ch10_Round7Repair
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Classical
-- Round eight alignment module: the goal corollary obligations are taken from the
-- published v2 repairs, whose statements carry the branching, path, cadlag and
-- endpoint-absorption hypotheses that the first repair attempt left out, and the
-- Theorem 10.7 obligation is taken from the published v3 repair, which uses the
-- positive-time stopped progeny clock. Each interface below is a verbatim copy of
-- the corresponding published card statement, so the imported card and the
-- interface are the same term.
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD

namespace Kyprianou.Ch10.Round8

/-- Copy-in interface for the published v2 repair of Corollary 10.8.
    (card `result_10_8_v2`). -/
def certCorollary10_8_v2 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
    HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
    Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
    HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
    (∀ (x a : Time), 0 < x → x ≤ a →
    ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
    (Y.law x {ω | populationSup Y ω ≤ (a : Mass)}).toReal = W (a - x) / W a) ∧
    (∀ x : Time, 0 < x →
    Y.law x {ω | populationSup Y ω < ⊤} =
    Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
    ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
    ¬ SupercriticalMechanism (Mechanism.psi T))

/-- Copy-in interface for the published v2 repair of Corollary 10.9.
    (card `result_10_9_v2`). -/
def certCorollary10_9_v2 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
    HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
    Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
    HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
    ∀ (x q : Time), 0 < x →
    (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
    Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))

/-- Copy-in interface for the published v3 repair of Theorem 10.7.
    (card `result_10_7_v3`). -/
def certTheorem10_7_v3 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T


/-- The sixteen obligations of the repaired chapter main theorem, third revision.
    The second revision imported the first repair attempt, whose statements omitted
    the branching, path, cadlag and endpoint-absorption hypotheses, so those two
    conjuncts were not obligations anyone could discharge. The three corollaries now
    come from the published repairs, which carry those hypotheses. -/
def chapterTenMainResultsRepairedV3 : Prop :=
    Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round8.certTheorem10_7_v3 ∧
  Kyprianou.Ch10.Round8.certCorollary10_8_v2 ∧
  Kyprianou.Ch10.Round8.certCorollary10_9_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_12 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3


end Kyprianou.Ch10.Round8


