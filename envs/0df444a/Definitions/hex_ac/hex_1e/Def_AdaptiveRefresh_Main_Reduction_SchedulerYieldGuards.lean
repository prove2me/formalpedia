-- Prove2me | Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:55:05.042057+00:00
-- url     : https://prove2.me/theorems/ac1e1f87-617e-5100-9e77-2b501bc23cf9
-- title:
--   Paused yields and protected program blocks
-- statement:
--   Define the interface for resuming a yield and running a program block with a guard on the program counter.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable def pausedYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (ω : ℕ → ℝ) (s : InteractionState) : InteractionState :=
  onlineStep P n m b T ε G dec (fun _ => ([], [])) ω s

noncomputable def resumeYield (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate) : InteractionState :=
  if T + 1 ≤ paused.outputs.length then paused else
    match deliver n m b dec paused.G msg with
    | none => paused
    | some G =>
      { paused with
        G := G
        message := msg
        done := false
        history := (paused.history.1 ++ msg.1, paused.history.2.1 ++ msg.2, paused.history.2.2) }

def bernsteinGuardedBlock (address : ℕ) (code : OnlineProgram) : OnlineProgram :=
  List.replicate address (.core .halt) ++ code

def bernsteinProtectBefore (cut : ℕ) (P : OnlineProgram) : OnlineProgram :=
  bernsteinGuardedBlock cut (P.drop cut)

end AdaptiveRefresh.Main.Reduction


