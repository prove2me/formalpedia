-- Prove2me | Definitions.hex_00.hex_b6.Def_PvsNP_NativeRelationalSummary
-- name    : PvsNP_NativeRelationalSummary
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T06:13:01.933405+00:00
-- url     : https://prove2.me/theorems/00b69e85-a864-50e3-8876-8ebd53d69315
-- title:
--   Finite-coordinate relation certificates for native work tapes
-- statement:
--   A relation checks a tuple of symbols at chosen signed work-tape addresses. A certificate state supplies indexed relations, a guard on the scanned symbols, a successor state, and a rank. Each guard or successor relation cites finitely many prior relations. To justify a successor claim, substitute writes at the old head positions and use the cited relations and the scanned tuple.
-- source:
--   Address-indexed tape summaries, https://prove2.me/theorems/2c06ed26-5ef3-5620-a5f3-5d537224845f .

import Definitions.hex_b2.hex_e8.Def_PvsNP_NativeCellSummary

set_option autoImplicit false

namespace PvsNP.RelationalTapePatches

variable {Cell Symbol : Type*}

abbrev Store (Cell Symbol : Type*) := Cell → Symbol
abbrev Patch (Cell Symbol : Type*) := Cell → Option Symbol

def applyPatch (p : Patch Cell Symbol) (s : Store Cell Symbol) : Store Cell Symbol :=
  fun i => (p i).getD (s i)

end PvsNP.RelationalTapePatches

namespace PvsNP.NativeRelationalSummary

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.AddressTapeReplay PvsNP.WorkTapeAlphabet
open PvsNP.NativeCellSummary (Control project advanceControl)
open PvsNP.RelationalTapePatches (Store Patch applyPatch)

abbrev Address (d : Desc) := Fin d.tapes × ℤ
abbrev Memory (d : Desc) := Store (Address d) Symbol

structure Clause (d : Desc) (arity : ℕ) where
  addresses : Fin arity → Address d
  valid : (Fin arity → Symbol) → Prop

def Clause.holds {d : Desc} {arity : ℕ} (clause : Clause d arity) (memory : Memory d) : Prop :=
  clause.valid (fun j => memory (clause.addresses j))

def memoryOf (d : Desc) (c : SCfg) : Memory d :=
  fun address => cell (tapeAt c.workTapes address.1.val) address.2

def readProfile {d : Desc} (c : Control d) (memory : Memory d) : List Symbol :=
  List.ofFn fun k => memory (k, c.head k)

def writePatch {d : Desc} (c : Control d) (a : Act) : Patch (Address d) Symbol :=
  fun address => if address.2 = c.head address.1 then (actAt a.workTapes address.1.val).1 else none

structure Plan (d : Desc) (arity : ℕ) (State Query : Type*) where
  start : State
  clause : State → Query → Clause d arity
  advance : Control d → State → List Symbol → State
  invariant : Control d → State → Prop
  rank : Control d → State → ℕ
  readGuard : Control d → State → List Symbol → Prop
  readSupport : Control d → State → List Query
  transferSupport : Control d → State → List Symbol → Query → List Query

def Plan.holdsOn {d : Desc} {arity : ℕ} {State Query : Type*}
    (plan : Plan d arity State Query) (s : State) (queries : List Query) (memory : Memory d) : Prop :=
  ∀ q ∈ queries, (plan.clause s q).holds memory

structure Valid {d : Desc} {arity : ℕ} {State Query : Type*}
    (x : List ℕ) (As : Alphabets) (plan : Plan d arity State Query) : Prop where
  positive : ∀ c s, plan.invariant c s → 0 < plan.rank c s
  guard : ∀ c s memory, plan.invariant c s →
    plan.holdsOn s (plan.readSupport c s) memory → plan.readGuard c s (readProfile c memory)
  progress : ∀ c s reads, plan.invariant c s → admitted As reads = true → plan.readGuard c s reads →
    let a := selectAct d c.state (inputSymbol x c.input) reads
    let next := plan.advance c s reads
    let control := advanceControl x c a
    a.output = some 0 ∨ (plan.invariant control next ∧ plan.rank control next < plan.rank c s)
  transfer : ∀ c s reads q memory, plan.invariant c s → admitted As reads = true →
    plan.readGuard c s reads → readProfile c memory = reads →
    plan.holdsOn s (plan.transferSupport c s reads q) memory →
    let a := selectAct d c.state (inputSymbol x c.input) reads
    a.output ≠ some 0 →
    (plan.clause (plan.advance c s reads) q).holds (applyPatch (writePatch c a) memory)

end PvsNP.NativeRelationalSummary


