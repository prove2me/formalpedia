-- Prove2me | Definitions.hex_15.hex_21.Def_Kyprianou_Ch10_Round25
-- name    : Kyprianou_Ch10_Round25
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T12:44:07.841454+00:00
-- url     : https://prove2.me/theorems/15213a1e-5b1d-5fdc-8708-1b36c77105e2
-- title:
--   Round twenty-five pinning of the repaired Exercise 10.3
-- statement:
--   Round twenty-five pinning: the sixteenth obligation of the chapter main theorem, the repaired Exercise 10.3, with the critical part and the logarithmic part copied in verbatim.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-five pinning of the repaired Exercise 10.3

import Definitions.hex_5e.hex_95.Def_Kyprianou_Ch10_Round24
import Definitions.hex_f8.hex_8e.Def_Kyprianou_Ch10_Round19
import Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
import Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning

open Filter Set ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration levyDensity conditional extinction)

namespace Kyprianou.Ch10.Round25

/-- pageman pinned copy of the repaired critical part of Exercise 10.3. The body is the
    body of `Kyprianou.Ch10.Exercise103Repair.CriticalPart` copied in verbatim: the source
    bundle of the book, the critical right slope at the origin, the growth clause at
    infinity, and the almost-sure right-continuity of the population under the conditioned
    law. That last clause is the interface on which the escape mechanism lives, and it is
    the clause the book does not state: it is the part that does not transplant. -/
def certExercise10_3_critical {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (0 : EReal) → T.killing = 0 →
  Tendsto (fun θ : Time => deriv (fun r : ℝ => Mechanism.psi T r.toNNReal) (θ : ℝ)) atTop atTop →
  StageD.GreyAtInfinity T →
  ∀ x : Time, 0 < x → ∀ C : Conditioning.CandidateLaw Ω,
    StageDConditioning.IsPopulationConditioning Y 0 x C →
    (∀ᵐ w ∂C.tilted, ∀ t : Time,
      Tendsto (fun s : Time => Y.process s w) (nhdsWithin t (Ici t)) (nhds (Y.process t w))) →
    C.tilted {w | Tendsto (fun t : Time => Y.process t w) atTop (nhds ⊤)} = 1


/-- pageman pinned copy of the repaired logarithmic part of Exercise 10.3. The body is the
    body of `Kyprianou.Ch10.Exercise103Repair.LogarithmicPart` copied in verbatim: the exact
    remainder identity over `(0, theta]`, and the criterion that the near-zero reciprocal
    integral is finite exactly when the large-jump logarithmic moment is finite. The two
    criteria are identified by cancelling the common singular factor, never by evaluating
    the near-zero integral itself. -/
def certExercise10_3_logarithmic (T : Mechanism.Parameters) (ρ : ℝ) : Prop :=
  T.killing = 0 → HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 < ρ →
  (∀ θ : Time,
      (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s)/s^2) ∂volume) =
        ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
          ∫⁻ z : Time, (z : Mass) * ENNReal.ofReal
            (∫ r in Ioc (0 : ℝ) ((θ : ℝ)*(z : ℝ)),
              (Real.exp (-r) - 1 + r) / r^2 ∂volume) ∂T.jumps) ∧
  (StageDExercises.FiniteXLogX T ↔ ∃ ε : Time, 0 < ε ∧
      (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
        ENNReal.ofReal (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤)


/-- pageman pinned copy of the repaired Exercise 10.3, the conjunction of the two unchanged
    source parts and the two repaired parts. The body is the body of
    `Kyprianou.Ch10.Exercise103Repair.FullExercise` copied in verbatim, so this interface and
    the statement of the Proved card `Kyprianou.Ch10.Exercise103Repair.full_exercise_10_3`
    are the same term. -/
def certExercise10_3_v2 : Prop :=
  StageD1Certificates.certExercise10_3_i ∧
  (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ Y : CSBPRaw Ω, ∀ T : Mechanism.Parameters, certExercise10_3_critical Y T) ∧
  (∀ T : Mechanism.Parameters, ∀ ρ : ℝ, certExercise10_3_logarithmic T ρ) ∧
  StageD1Certificates.certExercise10_3_iv

/-- The sixteen obligations of the repaired chapter main theorem, eighth revision.

    Fifteen obligations are exactly those of the seventh revision. The sixteenth is replaced by
    pageman's own pinned interface for the repaired Exercise 10.3, so that the sixteenth
    obligation is discharged by the Proved card
    `Kyprianou.Ch10.Exercise103Repair.full_exercise_10_3` (89aff328) instead of the source type
    `Kyprianou.Ch10.StageD1Certificates.certExercise10_3`, which is the open leaf
    `Kyprianou.Ch10.Draft.exercise_10_3` (9feca95d). The replacement is a transplant and the
    deviation is recorded: the repaired critical part adds the almost-sure right-continuity
    of the population under the conditioned law, and the repaired logarithmic part drops three
    source hypotheses. -/
def chapterTenMainResultsRepairedV8 : Prop :=
    Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.Round24.certTheorem10_2_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round8.certTheorem10_7_v3 ∧
  Kyprianou.Ch10.Round19.certCorollary10_8_v3 ∧
  Kyprianou.Ch10.Round8.certCorollary10_9_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.Round24.certTheorem10_12_v3 ∧
  Kyprianou.Ch10.Round24.certLemma10_13_v3 ∧
  Kyprianou.Ch10.Round24.certLemma10_14_v3 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.Round18.certExercise10_2_repaired_v2 ∧
  Kyprianou.Ch10.Round25.certExercise10_3_v2

end Kyprianou.Ch10.Round25


