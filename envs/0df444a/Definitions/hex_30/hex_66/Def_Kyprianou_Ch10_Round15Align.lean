-- Prove2me | Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
-- name    : Kyprianou_Ch10_Round15Align
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T03:42:58.066848+00:00
-- url     : https://prove2.me/theorems/306641db-bef3-5f77-a49d-9a86121ce414
-- title:
--   Round fifteen alignment of the repaired goal with the published repair of Exercise 10.2
-- statement:
--   The fourth revision of the repaired chapter main theorem. The third revision imported the Exercise 10.2 card the platform refutes with a Proved counterexample, so that goal could never resolve. This revision replaces that one conjunct with the published repair of Exercise 10.2, whose statement is copied in verbatim, so the imported card and the interface are the same term. The other fifteen obligations are unchanged.
-- source:
--   Kyprianou (2006), Chapter 10; round fifteen: fourth revision of the repaired chapter main theorem, replacing the refuted Exercise 10.2 card with the published repair

import Definitions.hex_ff.hex_65.Def_Kyprianou_Ch10_Round8Align
import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
-- Round fifteen alignment module: the third revision of the repaired chapter
-- main theorem is false as stated, because its Exercise 10.2 obligation is the
-- card the platform refutes with a Proved counterexample
-- (Kyprianou.Ch10.Draft.exercise_10_2, Disproved). This fourth revision
-- replaces that single conjunct with the published repair
-- (Kyprianou.Ch10.Draft.exercise_10_2_repaired), whose statement is copied in
-- verbatim below, so the imported card and the interface are the same term.
-- The other fifteen obligations are unchanged and are still carried by the
-- published repairs of Corollaries 10.8 and 10.9 and of Theorem 10.7.
open Kyprianou.Ch10

namespace Kyprianou.Ch10.Round15

/-- Copy-in interface for the published repair of Exercise 10.2
    (card `Kyprianou.Ch10.Draft.exercise_10_2_repaired`). The body below is the
    published card statement, copied in verbatim. -/
def certExercise10_2_repaired : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        Levy.HasLevyLaw X →
        HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal,
          HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
        (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
        (∀ (x q : Time), 0 < x → 0 < q →
          ∀ (C : Conditioning.CandidateLaw Ω) (kill : Ω → Mass)
            (f : Time → Time),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Killing.HasExponentialKilling (X.law (x : ℝ)) kill q →
            IndependentKilling X kill →
            Continuous f → HasCompactSupport f →
              (∫⁻ t in Set.Ici (0 : ℝ),
                ENNReal.ofReal (Real.exp (-((q : ℝ) * t))) *
                (∫⁻ ω, (f (Real.toNNReal (X.path (Real.toNNReal t) ω)) : Mass) ∂ C.tilted) ∂
                  (volume : Measure ℝ)) =
              ENNReal.ofReal
                ((Progeny.rightInverse (Mechanism.psi T) q).toReal /
                  ((q : ℝ) * (x : ℝ))) *
              (∫⁻ y in Set.Ioc (0 : ℝ) (x : ℝ),
                ENNReal.ofReal
                  (Real.exp (-((Progeny.rightInverse (Mechanism.psi T) q).toReal * y))) *
                (∫⁻ z : Mass,
                  (f (Real.toNNReal ((x : ℝ) + z.toReal - y)) : Mass) *
                  ENNReal.ofReal ((x : ℝ) + z.toReal - y) ∂
                  (X.law (x : ℝ)).map (Kyprianou.Ch10.StageDExercises.runningSup X x kill)) ∂
                    (volume : Measure ℝ))) ∧
        (∀ x : Time, 0 < x →
          ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
            ∀ B : Set ℝ, MeasurableSet B →
              (∫⁻ t in Set.Ici (0 : ℝ),
                C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
                  (volume : Measure ℝ)) =
              (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
                ENNReal.ofReal ((y / (x : ℝ)) *
                  (W (Real.toNNReal y) -
                    (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
                  (volume : Measure ℝ))) ∧
        (CriticalMechanism (Mechanism.psi T) →
          ∀ (x : Time), 0 < x →
            ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
              Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
              Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
              Continuous W →
              (∀ (y z : ℝ), 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
                C.tilted {ω | Kyprianou.Ch10.StageDExercises.firstAbove X z ω <
                  Kyprianou.Ch10.StageDExercises.firstBelow X y ω} =
                  ENNReal.ofReal (1 -
                    (y / (x : ℝ)) *
                      (W (Real.toNNReal ((z : ℝ) - (x : ℝ))) /
                        W (Real.toNNReal (z - y))))) ∧
              C.tilted {ω | Tendsto (fun t : Time => X.path t ω) atTop atTop} = 1)

/-- The sixteen obligations of the repaired chapter main theorem, fourth
    revision. The third revision carried the Exercise 10.2 obligation as
    `certExercise10_2`, which is definitionally the statement of the card
    `Kyprianou.Ch10.Draft.exercise_10_2`, and that card is Disproved, so the
    third revision could never resolve. This revision carries the published
    repair of Exercise 10.2 instead. The other fifteen obligations are
    unchanged. -/
def chapterTenMainResultsRepairedV4 : Prop :=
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
  Kyprianou.Ch10.Round15.certExercise10_2_repaired ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3

end Kyprianou.Ch10.Round15


