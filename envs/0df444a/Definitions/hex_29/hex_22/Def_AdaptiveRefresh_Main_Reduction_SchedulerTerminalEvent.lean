-- Prove2me | Definitions.hex_29.hex_22.Def_AdaptiveRefresh_Main_Reduction_SchedulerTerminalEvent
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerTerminalEvent
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T01:23:01.978774+00:00
-- url     : https://prove2.me/theorems/2922f275-0116-52f3-9840-ad0344cccbfd
-- title:
--   Terminal scheduler event with certified output frames
-- statement:
--   Require termination and all output, accuracy, and work bounds on the recorded frames.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
import Definitions.hex_b4.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseReduction
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable def schedulerTerminalEvent (B : ResourceBounds) (n m : ℕ) (ε : ℝ) :
    Set InteractionState :=
  {s | (s.done = true ∨ s.machine.halted = true ∧ ¬UnweightedInput s.G) ∧
    0 < s.outputs.length ∧ ((observedFrame s 0).2.2 : ℝ) ≤ initBudget B n m ε ∧
    ∀ i < s.outputs.length, let f := observedFrame s i
      ValidGraph n f.1 ∧ SpectralApprox n ε f.1 f.2.1 ∧ ReweightedSubgraph n f.1 f.2.1 ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε}

end AdaptiveRefresh.Main.Reduction


