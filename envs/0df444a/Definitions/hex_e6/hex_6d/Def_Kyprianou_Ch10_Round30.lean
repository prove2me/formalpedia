-- Prove2me | Definitions.hex_e6.hex_6d.Def_Kyprianou_Ch10_Round30
-- name    : Kyprianou_Ch10_Round30
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-09T09:45:56.90264+00:00
-- url     : https://prove2.me/theorems/e66d568d-1324-594a-be20-38224e5c0e40
-- title:
--   Round thirty guarded Exercise 10.3 and the eighth revision of the Chapter 10 main theorem
-- statement:
--   The guarded Exercise 10.3 of Kyprianou (2006), Chapter 10. The hypotheses are those of the published parent certificate; the conclusion is the conjunction of the four parts, with part (ii) taken under two guards and part (iii) under the logarithmic-moment guard. Part (ii) as printed is not derivable from its own hypotheses: the escape route needs the population path to be right-continuous almost surely under the tilted law, and the cadlag hypothesis gives right-continuity only under the original law, because the conditioned law is not known to be absolutely continuous with respect to it; the guard adds that clause and the growth of the mechanism, which is the reading of the Proved donor Exercise103Repair.exercise_10_3_critical_regular. Part (iii) clause (A), the Bochner identity between the scaled jump kernel and the closed form of the mechanism, is false as printed: without the logarithmic-moment hypothesis the Bochner integral of the non-integrable integrand is the junk value zero while the closed form carries sigma squared theta over two, so the identity would demand zero equals a positive number; the guard asserts clause (A) only under FiniteXLogX, which is the Proved donor Draft.exercise_10_3_iii_repaired. Clause (B) of part (iii) is unchanged. The published parent card certExercise10_3 is neither discharged nor retired: the deviation from the printed statement is recorded here and in the round thirty mission comment.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty guarded Exercise 10.3 and the eighth revision of the chapter main theorem

import Definitions.hex_5e.hex_95.Def_Kyprianou_Ch10_Round24
import Definitions.hex_e1.hex_9f.Def_Kyprianou_Ch10_Core05
import Definitions.hex_f8.hex_8e.Def_Kyprianou_Ch10_Round19
import Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
import Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

namespace Kyprianou.Ch10.Round30

/-- Guarded part (ii) of Exercise 10.3.

The source part (ii) asks that under `rho = 0` the tilted population escapes to
infinity almost surely.  The statement is well typed and non-vacuous, but it is
not derivable from its own hypotheses: the route through the escape infimum
needs the population path to be right-continuous almost surely *under the
tilted law*, and `HasCadlagPaths Y` gives right-continuity only almost surely
under the original law, because the conditioned law is not known to be
absolutely continuous with respect to it.  The guard adds that clause and the
growth of the mechanism, which is what the Proved donor
`Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular` uses. -/
def certExercise10_3_ii_v2 {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    Kyprianou.Ch10.StageD.MechanismGrows T →
    ∀ (x : Time), 0 < x →
      ∀ (C : Kyprianou.Ch10.Conditioning.CandidateLaw Ω),
        Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
        (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
          Tendsto (fun s : Time => Y.process s ω)
            (nhdsWithin t (Ici t)) (nhds (Y.process t ω))) →
        C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} = 1)

/-- Guarded part (iii) of Exercise 10.3.

Clause (A), the Bochner identity between the scaled jump kernel and the
closed form of the mechanism, is asserted only under `FiniteXLogX T`.
Without that hypothesis the statement is false: the Bochner integral of a
non-integrable function is the junk value zero, so the identity would demand
`0 = sigma^2 theta / 2`.  Clause (B), the equivalence with the logarithmic
moment condition, is unchanged.  This is the published statement of the Proved
card `Kyprianou.Ch10.Draft.exercise_10_3_iii_repaired`, copied in verbatim:
the imported card and this interface are the same term. -/
def certExercise10_3_iii_v2 {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (0 < rho →
    ((Kyprianou.Ch10.StageDExercises.FiniteXLogX T → ∀ θ : Time, 0 < θ →
       let I : ℝ :=
         ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
           (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂
             (volume : Measure ℝ)
       0 ≤ I ∧
       I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
         ∫ z : Time, (z : ℝ) *
           (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
             (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂
               (volume : Measure ℝ)) ∂ T.jumps) ∧
     (Kyprianou.Ch10.StageDExercises.FiniteXLogX T ↔
       ∃ epsilon : Time, 0 < epsilon ∧
         (∫⁻ s in Set.Ioc (0 : ℝ) (epsilon : ℝ),
           ENNReal.ofReal
             (1 / (rho * s) -
               1 / Mechanism.psi T (Real.toNNReal s)) ∂
                 (volume : Measure ℝ)) < ⊤)))

/-- The guarded Exercise 10.3, ninth revision of the exercise certificate.

The hypotheses are those of the published parent `certExercise10_3`.  The
conclusion is the conjunction of the four parts, with part (ii) taken under the
guard above and part (iii) taken under the `FiniteXLogX` guard.  Parts (i) and
(iv) are the published ones, unchanged. -/
def certExercise10_3_v2 : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (Kyprianou.Ch10.StageDExercises.exercise10_3_part_i Y T rho ∧
     Kyprianou.Ch10.Round30.certExercise10_3_ii_v2 Y T rho ∧
     Kyprianou.Ch10.Round30.certExercise10_3_iii_v2 Y T rho ∧
     Kyprianou.Ch10.StageDExercises.exercise10_3_part_iv Y T rho)

/-- The sixteen obligations of the repaired chapter main theorem, ninth revision.

Two obligations change against the seventh revision and the retired eighth.  Slot 1 now imports the
faithful certificate `certTheorem10_1` itself, which the Proved card
`Kyprianou.Ch10.Draft.result_10_1` establishes; the seventh revision imported
the strictly weaker guarded sibling, because at that time only the guarded
sibling had a proof.  Slot 16 now imports the guarded Exercise 10.3, for the
reason recorded in `certExercise10_3_v2`.  The remaining fourteen obligations
are unchanged. -/
def chapterTenMainResultsRepairedV9 : Prop :=
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_1 ∧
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
  Kyprianou.Ch10.Round30.certExercise10_3_v2

end Kyprianou.Ch10.Round30


