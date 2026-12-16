-- Prove2me | Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T00:38:26.524547+00:00
-- url     : https://prove2.me/theorems/ea828008-9aff-5f55-bf6d-9716f55a2ae0
-- title:
--   Product tape law for scheduler activations
-- statement:
--   Give each activation its own stream and define how a draw advances the selected stream.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace AdaptiveRefresh.Main.Reduction

abbrev BucketTape := ℕ → ℝ

/-- The mathematical product model assigns one fresh stream to each
activation slot, in the order instances are first initialized. -/
noncomputable def activationTapeLaw (k : ℕ) : Measure (Fin k → BucketTape) :=
  Measure.pi fun _ => continuousTapeLaw

instance (k : ℕ) : IsProbabilityMeasure (activationTapeLaw k) := by
  unfold activationTapeLaw
  infer_instance

def separateActivationTape {k : ℕ} (j : Fin (k + 1)) :
    (Fin (k + 1) → BucketTape) ≃ᵐ BucketTape × (Fin k → BucketTape) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => BucketTape) j

noncomputable def bucketUniform : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure bucketUniform := by
  refine ⟨?_⟩
  rw [bucketUniform, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

def shiftBucketTape (stream : BucketTape) : BucketTape :=
  fun i => stream (i + 1)

/-- Take the next draw from slot j and retain every unread stream. -/
def popActivationTape {k : ℕ} (j : Fin (k + 1))
    (tapes : Fin (k + 1) → BucketTape) : ℝ × (Fin (k + 1) → BucketTape) :=
  let parts := separateActivationTape j tapes
  (parts.1 0, (separateActivationTape j).symm (shiftBucketTape parts.1, parts.2))

noncomputable def nextStateLaw {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (μ : Measure State) : Measure State :=
  (μ.prod bucketUniform).map (Function.uncurry advance)

/-- The bucket scheduler sees only the current past state when it picks
a stream to advance. -/
def bucketScheduleStep {k : ℕ} {State : Type*}
    (select : State → Fin (k + 1)) (advance : State → ℝ → State)
    (p : State × (Fin (k + 1) → BucketTape)) : State × (Fin (k + 1) → BucketTape) :=
  let next := popActivationTape (select p.1) p.2
  (advance p.1 next.1, next.2)

/-- The executable schedule consumes the next draw from the single tape. -/
def sequentialScheduleStep {State : Type*} (advance : State → ℝ → State)
    (p : State × BucketTape) : State × BucketTape :=
  (advance p.1 (p.2 0), shiftBucketTape p.2)

end AdaptiveRefresh.Main.Reduction


