-- Prove2me | Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T01:05:18.492588+00:00
-- url     : https://prove2.me/theorems/afd80e77-bd9f-512e-bb6a-f12bc2d7592e
-- title:
--   Scheduler transitions that consume random samples
-- statement:
--   Identify the instructions that read a sample, and leave the unread tape unchanged when the scheduler takes a deterministic step. Define which activation owns each draw.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace AdaptiveRefresh.Main.Reduction

noncomputable def optionalSchedulerDraw {State Tape : Type*} (draw : Set State)
    (advance : State → ℝ → State) (pop : State → Tape → ℝ × Tape) (p : State × Tape) :
    State × Tape := by
  classical
  exact if p.1 ∈ draw then (advance p.1 (pop p.1 p.2).1,(pop p.1 p.2).2)
    else (advance p.1 0,p.2)

def schedulerDrawStates (P : OnlineProgram) : Set InteractionState :=
  {s | s.done = false ∧ s.machine.halted = false ∧ ∃ r, P[s.machine.pc]? = some (.uniform r)}

def schedulerSegmentTape (outer child : ℕ → ℝ) (start index : ℕ) (i : ℕ) : ℝ :=
  if i < start then outer i else child (index+(i-start))

def schedulerActiveSlot (slots : ℕ) (s : InteractionState) : Fin (slots+1) :=
  if h : s.machine.nr 1 < slots+1 then ⟨s.machine.nr 1,h⟩ else 0

noncomputable def bernsteinRoutedStep (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) :
    (InteractionState × (Fin (slots+1) → BucketTape)) → (InteractionState × (Fin (slots+1) → BucketTape)) :=
  optionalSchedulerDraw (schedulerDrawStates P)
    (fun s x => onlineStep P n m 0 T ε G false S (fun _ => x) s)
    (fun s => popActivationTape (schedulerActiveSlot slots s))

end AdaptiveRefresh.Main.Reduction


