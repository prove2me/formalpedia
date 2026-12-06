-- Prove2me | Definitions.hex_e4.hex_4f.Def_PvsNP_NativeSelfFeed
-- name    : PvsNP_NativeSelfFeed
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T07:25:58.427345+00:00
-- url     : https://prove2.me/theorems/e44f06e5-e0ef-5288-93d7-e7c748949fd2
-- title:
--   Native specialization by enacting the steps that read a fixed input prefix
-- statement:
--   Collect the first matching transition for each fixed prefix bit from blank work tapes, requiring that each transition advance the input head and stay live. Transform those transitions into a fresh prelude that holds the raw input still, replays the work actions and outputs, then enters the original descriptor. A missing advancing live transition returns the original descriptor. The empty prefix also leaves it unchanged.
-- source:
--   Exact one-way native prefix and suffix transport, https://prove2.me/theorems/6d4c30f3-b027-5a65-8f4e-fad1197e9a49 .

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.NativeSelfFeed

open Turing.MultiTapeTM.Universal

abbrev Row := Key × Act

structure Plan where
  rows : List Row
  target : ℕ
  tapes : List Tape

def lookup (d : Desc) (q : ℕ) (tapes : List Tape) (bit : Bool) : Option Row :=
  d.table.find? (·.1 = ⟨q, some bit.toNat, tapes.map Tape.read⟩)

def collect (d : Desc) : List Bool → ℕ → List Tape → Option Plan
  | [], q, tapes => some ⟨[], q, tapes⟩
  | bit :: rest, q, tapes => do
    let row ← lookup d q tapes bit
    if row.2.inputTape = .pos then
      let next ← row.2.state
      let tail ← collect d rest next (applyTapes tapes row.2.workTapes)
      some {tail with rows := row :: tail.rows}
    else
      none

def entry (stage target : ℕ) (rows : List Row) : ℕ :=
  if rows.isEmpty then target else stage

def heldAction (target : ℕ) (row : Row) : Act :=
  {row.2 with inputTape := .zero, state := some target}

def heldRows (stage dest : ℕ) (row : Row) : List Row :=
  [ (⟨stage, none, row.1.work⟩, heldAction dest row),
    (⟨stage, some 0, row.1.work⟩, heldAction dest row),
    (⟨stage, some 1, row.1.work⟩, heldAction dest row) ]

def scriptRows (target : ℕ) : ℕ → List Row → List Row
  | _, [] => []
  | stage, row :: rest =>
    heldRows stage (entry (stage+1) target rest) row ++ scriptRows target (stage+1) rest

def linked (d : Desc) (start : ℕ) (work : List Row) : Desc :=
  {d with q₀ := start, table := work ++ d.table}

/-- Above the initial state and every original row's source and target. -/
def fresh (d : Desc) : ℕ :=
  d.q₀ + (d.table.map fun row => row.1.state + row.2.state.getD 0).sum + 1

def build (d : Desc) (plan : Plan) : Desc :=
  linked d (entry (fresh d) plan.target plan.rows) (scriptRows plan.target (fresh d) plan.rows)

/-- Specialize on a fixed finite input prefix by collecting precisely its
advancing steps. Return the original descriptor when the test fails. -/
def feed (d : Desc) (front : List Bool) : Desc :=
  match collect d front d.q₀ (init d).workTapes with
  | none => d
  | some plan => build d plan

end PvsNP.NativeSelfFeed


