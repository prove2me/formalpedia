-- Prove2me | Definitions.hex_c1.hex_ac.Def_SscReturnStack
-- name    : SscReturnStack
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:20.589068+00:00
-- url     : https://prove2.me/theorems/c1ac8f71-2569-5069-bbb4-1bab47c14e11
-- title:
--   Depth-first calls and flat continuations
-- statement:
--   Implement suspended calls, child returns and final delivery in a flat self-delimiting tape stack with an additive length bound.

import Definitions.hex_60.hex_0d.Def_SscFrameExpr

namespace Ssc.WordCode.ReturnStack

open WordFunction WordRecords FrameExpr

abbrev Word := List Bool

def stack (frames : List Word) := stream frames []

theorem size (frames : List Word) :
    (stack frames).length=frames.length+2*(frames.map List.length).sum := by
  induction frames with
  | nil => rfl
  | cons x xs ih =>
    change (framed x (stack xs)).length=_
    simp only [framed,List.length_append,List.length_replicate,List.length_cons,List.map_cons,List.sum_cons,ih]
    omega

theorem fits (frames : List Word) (k : ℕ) (bound : ∀x∈frames,x.length≤k) :
    (stack frames).length≤frames.length*(2*k+1) := by
  induction frames with
  | nil => simp [stack,stream]
  | cons x xs ih =>
    have top := bound x List.mem_cons_self
    have tail := ih (fun y hy=>bound y (List.mem_cons_of_mem _ hy))
    change (framed x (stack xs)).length≤(xs.length+1)*(2*k+1)
    simp only [framed,List.length_append,List.length_replicate,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- A machine state stores a mode, the current request or its answer, and the flat stack of continuations. -/
def state (mode : ℕ) (arg tails : Word) := framed (natWord mode) (framed arg tails)
def opcode (x : Word) := (start x).length
def body (x : Word) := start (rest x)
def suffix (x : Word) := rest (rest x)
def flag (x : Word) : Word := if opcode x=3 then [] else [decide (opcode x=1)]

@[simp] theorem readState (m : ℕ) (x t : Word) :
    opcode (state m x t)=m ∧ body (state m x t)=x ∧ suffix (state m x t)=t := by
  simp [state,opcode,body,suffix,(split ..).1,(split ..).2]

def encoded {n} (m : ℕ) (x t : Expr n) := frame (number m) (frame x t)
def op {n} (x : Expr n) := first x
def payload {n} (x : Expr n) := first (FrameExpr.rest x)
def tail {n} (x : Expr n) := FrameExpr.rest (FrameExpr.rest x)

def branchFlag {n} (x : Expr n) : Expr n :=
  branch (equal (op x) (number 3)) (FrameExpr.literal [])
    (branch (equal (op x) (number 1)) (FrameExpr.literal [true]) (FrameExpr.literal [false]))

theorem branchValue {n} (x : Expr n) (s : Store n) : (branchFlag x).value s=flag (x.value s) := by
  change (if decide ((start _).length=(natWord 3).length) then [] else
    if decide ((start _).length=(natWord 1).length) then [true] else [false])=_
  simp only [lengthNat,decide_eq_true_eq,flag,opcode]
  by_cases done_ : (start (x.value s)).length=3 <;> by_cases leaf : (start (x.value s)).length=1 <;> simp [done_,leaf]

variable (step : Store 2 → Word) (resume : Store 3 → Word)

/-- A return pops exactly one saved frame. At the root it leaves the answer for the final tape conversion. -/
def deliver (ctx result tails : Word) :=
  if tails.length=0 then state 3 result [] else state 0 (resume ![ctx,start tails,result]) (rest tails)

def advance (ctx raw : Word) :=
  let tails := suffix raw
  if opcode raw=2 then deliver resume ctx (body raw) tails else
    let cmd := step ![ctx,body raw]
    let x := body cmd
    if opcode cmd=0 then state 0 x tails else
    if opcode cmd=1 then state 0 x (framed (suffix cmd) tails) else
    if opcode cmd=2 then deliver resume ctx x tails else state 1 x tails

def completeLeaf (raw value : Word) := state 2 value (suffix raw)

variable {step resume}

def restore {n} (R : Routine resume) (ctx val tails : Expr n) : Expr n :=
  let f := ofRoutine (three R ctx.code (first tails).code val.code)
  branch (equal tails (number 0)) (encoded 3 val (FrameExpr.literal [])) (encoded 0 f (FrameExpr.rest tails))

theorem restoreValue {n} (R : Routine resume) (ctx val tails : Expr n) (s : Store n) :
    (restore R ctx val tails).value s=deliver resume (ctx.value s) (val.value s) (tails.value s) := by
  change (if decide ((tails.value s).length=(natWord 0).length) then _ else _)=_
  simp only [lengthNat,decide_eq_true_eq,deliver]; rfl

def machineStep (F : Routine step) (R : Routine resume) : Expr 2 :=
  let ctx := FrameExpr.argument (0:Fin 2)
  let input := FrameExpr.argument (1:Fin 2)
  let tails := tail input
  let command := ofRoutine (two F ctx.code (payload input).code)
  let x := payload command
  let code := op command
  branch (equal (op input) (number 2)) (restore R ctx (payload input) tails) <|
    branch (equal code (number 0)) (encoded 0 x tails) <|
    branch (equal code (number 1)) (encoded 0 x (frame (tail command) tails)) <|
    branch (equal code (number 2)) (restore R ctx x tails) (encoded 1 x tails)

theorem stepValue (F : Routine step) (R : Routine resume) (s : Store 2) :
    (machineStep F R).value s=advance step resume (s 0) (s 1) := by
  simp only [machineStep,FrameExpr.branch,ofRoutine,whenTrue,restoreValue]
  change (if decide ((start (s 1)).length=(natWord 2).length) then _ else
    if decide ((start _).length=(natWord 0).length) then _ else
    if decide ((start _).length=(natWord 1).length) then _ else
    if decide ((start _).length=(natWord 2).length) then _ else _)=_
  simp only [lengthNat,decide_eq_true_eq,advance,opcode]
  rfl

theorem pop (resume : Store 3 → Word) (ctx result parent : Word) (frames : List Word) :
    deliver resume ctx result (stack (parent::frames))=state 0 (resume ![ctx,parent,result]) (stack frames) := by
  change deliver resume ctx result (framed parent (stack frames))=_
  rw [deliver,if_neg (by simp [framed]),(split ..).1,(split ..).2]

end Ssc.WordCode.ReturnStack


