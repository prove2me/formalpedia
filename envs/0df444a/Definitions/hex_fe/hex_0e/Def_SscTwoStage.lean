-- Prove2me | Definitions.hex_fe.hex_0e.Def_SscTwoStage
-- name    : SscTwoStage
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:11.43931+00:00
-- url     : https://prove2.me/theorems/fe0ef790-b158-5a2e-ba2a-29cb8c0c8f0d
-- title:
--   Two finite-control routines with data-dependent returns
-- statement:
--   Dispatch between linked finite-control programs and bound their exact composite instruction trace.

import Definitions.hex_18.hex_2c.Def_SscWorkflowSequence

namespace Ssc.StackCode.Workflow.TwoStage

def parts {k : ℕ} (a b : Routine k) : Bool→Routine k
  | false => a
  | true => b

def select {k : ℕ} (flag : Fin k) : Bool→Route k Bool :=
  fun _=>.test flag none (some false) (some true)

def machine {k : ℕ} (flag : Fin k) (a b : Routine k) := linked (parts a b) (select flag) false

/-- A nonempty trace of calls. Each call supplies a run of its finite instruction table.
The branch is read from the output stack bank after that run. -/
inductive Path {k : ℕ} (flag : Fin k) (a b : Routine k) (space : ℕ) : Bool→Banks k→ℕ→ℕ→Banks k→Prop
  | last {phase input output time} (call : (parts a b phase).Returns space input time output)
      (done_ : ((select flag phase).select output)=none) : Path flag a b space phase input 1 time output
  | next {phase other input after_ output time n total} (call : (parts a b phase).Returns space input time after_)
      (go : ((select flag phase).select after_)=some other) (tail : Path flag a b space other after_ n total output) :
      Path flag a b space phase input (n+1) (time+total) output

theorem compile {k flag a b space phase input visits cost output}
    (path : @Path k flag a b space phase input visits cost output) :
    Execution (parts a b) (select flag) space phase input (cost+visits) output := by
  induction path with
  | last call end_ => exact .finish call end_
  | next call go tail ih =>
    convert Execution.next call go ih using 1 <;> omega

theorem run {k flag a b space input visits cost output}
    (path : @Path k flag a b space false input visits cost output) :
    (machine flag a b).Returns space input (cost+visits) output := linkedReturns (compile path)

end Ssc.StackCode.Workflow.TwoStage


