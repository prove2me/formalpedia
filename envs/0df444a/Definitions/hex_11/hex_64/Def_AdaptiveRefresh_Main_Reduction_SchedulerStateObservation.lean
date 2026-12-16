-- Prove2me | Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T01:10:14.307972+00:00
-- url     : https://prove2.me/theorems/116498ac-6c69-58c2-ba15-fa73f38ed556
-- title:
--   Observable scheduler state and completed frames
-- statement:
--   Represent the complete scheduler state using RAM fields, the visible history, and each completed output with its work count.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_25.hex_bc.Def_AdaptiveRefresh_Main_Reduction_MeasurableMachine

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private abbrev MachineObservation :=
  ℕ × Bool × (ℕ → ℕ) × (ℕ → ℝ) × (ℕ → ℕ) × (ℕ → ℝ)

abbrev FrameObservation := Graph × Graph × ℕ

def observedFrame (s : InteractionState) (i : ℕ) : FrameObservation :=
  (s.outputs[i]?.map fun o => (o.G,o.H,o.work)).getD ([],[],0)

private abbrev StateObservation :=
  MachineObservation × Graph × EncodedUpdate × History × ℕ × ℕ × Bool × (ℕ → FrameObservation)

private def observeState (s : InteractionState) : StateObservation :=
  ((s.machine.pc,s.machine.halted,s.machine.nr,s.machine.rr,s.machine.nm,s.machine.rm),
    s.G,s.message,s.history,s.outputs.length,s.work,s.done,observedFrame s)

/-- The complete checkpoint history is represented by its length and
coordinatewise observations. This retains real-valued output weights. -/
noncomputable def schedulerInteractionSpace : MeasurableSpace InteractionState :=
  MeasurableSpace.comap observeState inferInstance

end AdaptiveRefresh.Main.Reduction


