-- Prove2me | Definitions.hex_f9.hex_11.Def_SscReturnTransitions
-- name    : SscReturnTransitions
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:37.993431+00:00
-- url     : https://prove2.me/theorems/f9115641-efd3-58d9-8331-6c36fce6c8d8
-- title:
--   Stack calls and returns
-- statement:
--   Execute a single continuation transfer, including root termination and return to a suspended parent.

import Definitions.hex_c1.hex_ac.Def_SscReturnStack

namespace Ssc.WordCode.ReturnStack

open WordFunction WordRecords

@[simp] theorem opState (m : ℕ) (x trail : Word) : opcode (state m x trail)=m := (readState ..).1
@[simp] theorem bodyState (m : ℕ) (x trail : Word) : body (state m x trail)=x := (readState ..).2.1
@[simp] theorem tailState (m : ℕ) (x trail : Word) : suffix (state m x trail)=trail := (readState ..).2.2
@[simp] theorem tagState (m : ℕ) (x trail : Word) :
    flag (state m x trail)=(if m=3 then [] else [decide (m=1)]) := by simp only [flag,opState]

variable (step : Store 2 → Word) (resume : Store 3 → Word) (ctx node trail : Word)

theorem again {y extra} (cmd : step ![ctx,node]=state 0 y extra) :
    advance step resume ctx (state 0 node trail)=state 0 y trail := by simp [advance,cmd]

theorem push {child saved} (cmd : step ![ctx,node]=state 1 child saved) :
    advance step resume ctx (state 0 node trail)=state 0 child (framed saved trail) := by simp [advance,cmd]

theorem answer {y extra} (cmd : step ![ctx,node]=state 2 y extra) :
    advance step resume ctx (state 0 node trail)=deliver resume ctx y trail := by simp [advance,cmd]

theorem requestLeaf {y extra} (cmd : step ![ctx,node]=state 3 y extra) :
    advance step resume ctx (state 0 node trail)=state 1 y trail := by simp [advance,cmd]

theorem leafReturned (y : Word) : advance step resume ctx (state 2 y trail)=deliver resume ctx y trail := by simp [advance]

theorem atRoot (result : Word) : deliver resume ctx result []=state 3 result [] := by simp [deliver]

theorem atParent (result saved : Word) : deliver resume ctx result (framed saved trail)=state 0 (resume ![ctx,saved,result]) trail := by
  rw [deliver,if_neg (by simp [framed]),(split ..).1,(split ..).2]

end Ssc.WordCode.ReturnStack


