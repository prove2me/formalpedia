-- Prove2me | Definitions.hex_02.hex_2f.Def_Kyprianou_Ch10_Exercise103RepairV2
-- name    : Kyprianou_Ch10_Exercise103RepairV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-07T02:06:51.097119+00:00
-- url     : https://prove2.me/theorems/022f9af4-1b88-5af7-9757-60f2df6cf1ae
-- title:
--   Exercise 10.3: conditioned CSBP and the logarithmic moment
-- statement:
--   Keep all four parts. Preserve the original tilted transform and stationary-limit assertions, require right continuity under the tilted law for pathwise escape, and state the nonnegative logarithmic remainder identity in extended integrals.
-- source:
--   Kyprianou (2006), Exercise 10.3.

import Definitions.hex_e1.hex_9f.Def_Kyprianou_Ch10_Core05

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch10.Exercise103Repair

/-- All the inherited source hypotheses for the repaired critical part. -/
def CriticalPart {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters) : Prop :=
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

/-- The nonnegative integrals also represent genuine divergence when
the large-jump logarithmic moment is infinite. -/
def LogarithmicPart (T : Mechanism.Parameters) (ρ : ℝ) : Prop :=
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

/-- Both unchanged source parts and both repairs. -/
def FullExercise : Prop :=
  StageD1Certificates.certExercise10_3_i ∧
  (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ Y : CSBPRaw Ω, ∀ T : Mechanism.Parameters, CriticalPart Y T) ∧
  (∀ T : Mechanism.Parameters, ∀ ρ : ℝ, LogarithmicPart T ρ) ∧
  StageD1Certificates.certExercise10_3_iv

end Kyprianou.Ch10.Exercise103Repair


