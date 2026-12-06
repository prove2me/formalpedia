-- Prove2me | Definitions.hex_df.hex_f8.Def_SscStackWorkflow
-- name    : SscStackWorkflow
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:41.004076+00:00
-- url     : https://prove2.me/theorems/dff842ac-641e-520c-8791-29e84e65ee44
-- title:
--   Linking finite stack instruction tables
-- statement:
--   A finite family of routines shares the same stack bank. Each return dispatches by a fixed jump or by inspecting one stack, and complete traces concatenate with bounded peak storage.

import Definitions.hex_bb.hex_aa.Def_SscRepeatedProgram
import Mathlib.Data.Fintype.Sigma

namespace Ssc.StackCode.Workflow

/-- Each routine has its own fixed finite instruction table. All routines use the same stacks. -/
structure Routine (k : ℕ) where
  State : Type
  [finiteState : Fintype State]
  code : Program k State
  entry : State

attribute [instance] Routine.finiteState

def Routine.Returns {k} (P : Routine k) (B : ℕ) (input : Banks k) (t : ℕ) (out : Banks k) : Prop :=
  ∃ q, P.code q=.halt ∧ Run P.code B (P.entry,input) t (q,out)

inductive Route (k : ℕ) (I : Type) where
  | go (next : Option I)
  | test (port : Fin k) (empty zero one : Option I)

def Route.select {k I} (s : Banks k) : Route k I → Option I
  | .go next => next
  | .test port e z o => match s port with | []=>e | false::_=>z | true::_=>o

abbrev Control {k I} (parts : I→Routine k) := Option ((i : I) × (parts i).State)

def enter {k I} (parts : I→Routine k) (i : Option I) : Control parts :=
  i.map (fun j=>⟨j,(parts j).entry⟩)

def dispatch {k I} (parts : I→Routine k) : Route k I → Instr k (Control parts)
  | .go next => .jump (enter parts next)
  | .test p e z o => .access p (.peek (enter parts e) (enter parts z) (enter parts o))

private def mapOp {P Q : Type} (tag : P→Q) : Op P → Op Q
  | .push b z => .push b (tag z)
  | .peek x y z => .peek (tag x) (tag y) (tag z)
  | .pop x y z => .pop (tag x) (tag y) (tag z)

def table {k I} (parts : I→Routine k) (route : I→Route k I) : Program k (Control parts)
  | none => .halt
  | some ⟨i,q⟩ =>
    let mark := fun c=>(some ⟨i,c⟩:Control parts)
    match (parts i).code q with
    | .halt => dispatch parts (route i)
    | .jump next => .jump (mark next)
    | .access j op => .access j (mapOp mark op)

private theorem taggedAct {k P Q} (tag : P→Q) (j : Fin k) (op : Op P) (s : Banks k) :
    act j (mapOp tag op) s=(tag (act j op s).1,(act j op s).2) := by
  cases op with
  | push => rfl
  | peek a b c => cases h : s j with
    | nil => simp [mapOp,act,h]
    | cons x xs => cases x <;> simp [mapOp,act,h]
  | pop a b c => cases h : s j with
    | nil => simp [mapOp,act,h]
    | cons x xs => cases x <;> simp [mapOp,act,h]

private def tagged {k I} (parts : I→Routine k) (i : I) (c : (parts i).State × Banks k) :
    Control parts × Banks k := (some ⟨i,c.1⟩,c.2)

private theorem taggedStep {k I} (parts : I→Routine k) (route : I→Route k I) (i : I)
    {x y : (parts i).State × Banks k} (action : exec (parts i).code x=some y) :
    exec (table parts route) (tagged parts i x)=some (tagged parts i y) := by
  obtain ⟨q,s⟩ := x
  cases h : (parts i).code q with
  | halt => simp [exec,h] at action
  | jump a =>
    have eq : (a,s)=y := by simpa [exec,h] using action
    subst y; simp [tagged,exec,table,h]
  | access j op =>
    have eq : act j op s=y := by simpa [exec,h] using action
    subst y; simp [tagged,exec,table,h,taggedAct]

theorem includeRun {k I B t} (parts : I→Routine k) (route : I→Route k I) (i : I)
    {x y : (parts i).State × Banks k} (r : Run (parts i).code B x t y) :
    Run (table parts route) B (tagged parts i x) t (tagged parts i y) := by
  induction r with
  | stop _ hb => exact .stop _ hb
  | next hb step _ ih => exact .next hb (taggedStep parts route i step) ih

theorem handoff {k I} (parts : I→Routine k) (route : I→Route k I) (i : I)
    (q : (parts i).State) (s : Banks k) (stops : (parts i).code q=.halt) :
    exec (table parts route) (some ⟨i,q⟩,s)=some (enter parts ((route i).select s),s) := by
  cases r : route i with
  | go j => simp [exec,table,stops,r,dispatch,Route.select]
  | test j e z o => cases h : s j with
    | nil => simp [exec,table,stops,r,dispatch,act,h,Route.select]
    | cons b bs => cases b <;> simp [exec,table,stops,r,dispatch,act,h,Route.select]

/-- Every stage in this derivation supplies a run of its instruction table, including its
maximum occupied space. Successive calls reuse that space. -/
inductive Execution {k I} (parts : I→Routine k) (route : I→Route k I) (B : ℕ) :
    I → Banks k → ℕ → Banks k → Prop
  | finish {i s t a} (last : (parts i).Returns B s t a) (done_ : (route i).select a=none) :
    Execution parts route B i s (t+1) a
  | next {i j s a out t u} (first_ : (parts i).Returns B s t a) (go : (route i).select a=some j)
    (tail : Execution parts route B j a u out) : Execution parts route B i s (t+1+u) out

theorem Execution.run {k I B i s t out} {parts : I→Routine k} {route : I→Route k I}
    (steps : Execution parts route B i s t out) :
    Run (table parts route) B (enter parts (some i),s) t (none,out) := by
  induction steps with
  | @finish i s t a last done_ =>
    obtain ⟨q,halt,trace⟩ := last
    have path := includeRun parts route i trace
    have go := handoff parts route i q a halt
    rw [done_] at go
    exact path.concatenate (.next trace.endSize go (.stop _ trace.endSize))
  | @next i j s a out t u first_ next_ _ ih =>
    obtain ⟨q,halt,trace⟩ := first_
    have path := includeRun parts route i trace
    have go := handoff parts route i q a halt
    rw [next_] at go
    have changeStage : Run (table parts route) B (tagged parts i (q,a)) 1 (enter parts (some j),a) :=
      .next trace.endSize go (.stop _ trace.endSize)
    exact (path.concatenate changeStage).concatenate ih

end Ssc.StackCode.Workflow


