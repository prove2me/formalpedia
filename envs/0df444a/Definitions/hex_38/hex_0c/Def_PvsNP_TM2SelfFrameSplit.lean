-- Prove2me | Definitions.hex_38.hex_0c.Def_PvsNP_TM2SelfFrameSplit
-- name    : PvsNP_TM2SelfFrameSplit
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T07:58:01.852808+00:00
-- url     : https://prove2.me/theorems/380c614e-ef5b-5903-8b31-d4c97f5f701e
-- title:
--   A finite stack machine for splitting a self-delimiting Boolean frame
-- statement:
--   Read the leading frame from the input stack. Push each payload bit onto a buffer until the false delimiter, then restore the payload order onto the separate code stack. The original input stack retains the suffix at the handoff.
-- source:
--   Boolean framing and native prefix specialization, https://prove2.me/theorems/5067701f-c469-59d6-b390-9ddae6916383 .

import Mathlib
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic

set_option autoImplicit false

namespace PvsNP.TM2SelfFrameSplit

open Turing Turing.MultiTapeTM

inductive Stack
  | raw | reversed | code
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.raw, .reversed, .code}
  complete := by intro k; cases k <;> simp

inductive Label
  | tag | bit | restore
  deriving DecidableEq

instance : Fintype Label where
  elems := {.tag, .bit, .restore}
  complete := by intro q; cases q <;> simp

abbrev Statement := TM2.Stmt (fun _ : Stack => Bool) Label (Option Bool)
abbrev Config := TM2.Cfg (fun _ : Stack => Bool) Label (Option Bool)

def jump (q : Label) : Statement := .load (fun _ => none) (.goto fun _ => q)
def pop (k : Stack) (next : Statement) : Statement := .pop k (fun _ bit => bit) next
def pushBit (k : Stack) (next : Statement) : Statement := .push k (fun b => b.getD false) next
def reject : Statement := .load (fun _ => none) .halt
def succeed : Statement := .load (fun _ => some true) .halt

/-- Parse Turing.MultiTapeTM framing directly. The unread input stack is the
suffix, and a temporary reversal lets the decoded code retain its original
order on the other output stack. An incomplete frame halts without success. -/
def program : Label → Statement
  | .tag => pop .raw (.branch Option.isSome (.branch (fun b => b.getD false)
      (jump .bit) (jump .restore)) reject)
  | .bit => pop .raw (.branch Option.isSome (pushBit .reversed (jump .tag)) reject)
  | .restore => pop .reversed (.branch Option.isSome (pushBit .code (jump .restore)) succeed)

abbrev machine : FinTM2 where
  K := Stack
  k₀ := .raw
  k₁ := .code
  Γ _ := Bool
  Λ := Label
  main := .tag
  σ := Option Bool
  initialState := none
  m := program

def memory (raw reversed code : List Bool) : Stack → List Bool
  | .raw => raw
  | .reversed => reversed
  | .code => code

def live (q : Label) (raw reversed code : List Bool) : Config :=
  ⟨some q, none, memory raw reversed code⟩

def ready (code raw : List Bool) : Config := ⟨none, some true, memory raw [] code⟩

def rejected (reversed out : List Bool) : Config := ⟨none, none, memory [] reversed out⟩

abbrev step := TM2.step program

end PvsNP.TM2SelfFrameSplit


