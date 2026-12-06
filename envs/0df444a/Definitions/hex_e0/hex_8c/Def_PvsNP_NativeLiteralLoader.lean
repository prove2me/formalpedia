-- Prove2me | Definitions.hex_e0.hex_8c.Def_PvsNP_NativeLiteralLoader
-- name    : PvsNP_NativeLiteralLoader
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T07:05:54.209459+00:00
-- url     : https://prove2.me/theorems/e08c4f4d-cea3-5426-97fd-d38fa3855031
-- title:
--   Loading a Boolean literal into a native multitape descriptor
-- statement:
--   Add a prefix of rows with fresh state numbers. They write a fixed Boolean list on the first work tape in reverse order while preserving the raw input head. A silent step then enters the original worker. A parser proposes the literal by looking at the first row in each group of three.
-- source:
--   Native multitape simulation and work-tape initialization.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.NativeLiteralLoader

open Turing.MultiTapeTM.Universal

/-- Loader state numbers start above every worker key and target. -/
def boundary (worker : Desc) : ℕ :=
  worker.q₀ + (worker.table.map fun row => row.1.state + row.2.state.getD 0).sum + 1

def writeBit (bit : Bool) (next : ℕ) : Act :=
  ⟨.zero, [(some (some bit.toNat), .neg)], none, some next⟩

def handoff (start : ℕ) : Act :=
  ⟨.zero, [], none, some start⟩

def dispatch (width state : ℕ) (action : Act) : List (Key × Act) :=
  let scans := List.replicate width none
  [(⟨state, none, scans⟩, action),
    (⟨state, some 0, scans⟩, action),
    (⟨state, some 1, scans⟩, action)]

/-- The argument lists bits in order of writing, from right to left. -/
def loader (width target : ℕ) : ℕ → List Bool → List (Key × Act)
  | state, [] => dispatch width state (handoff target)
  | state, bit :: rest => dispatch width state (writeBit bit (state+1)) ++
      loader width target (state+1) rest

def specialize (worker : Desc) (literal : List Bool) : Desc :=
  {worker with
    q₀ := boundary worker
    table := loader worker.tapes worker.q₀ (boundary worker) literal.reverse ++ worker.table}

def blankTape : Tape := ⟨0, [], []⟩

def literalTape (written : List Bool) : Tape :=
  ⟨-(written.length : ℤ), [],
    match written with
    | [] => []
    | _ :: _ => none :: written.map (fun bit => some bit.toNat)⟩

def loaded (worker : Desc) (next : ℕ) (written : List Bool) : SCfg :=
  ⟨some next, 1, literalTape written :: List.replicate (worker.tapes - 1) blankTape⟩

/-- Recover the proposed literal from the first row of each dispatch
triple. The caller can use the result to reconstruct the full table. -/
def readWrites : List (Key × Act) → Option (List Bool)
  | row :: _ :: _ :: rest =>
    match row.2.workTapes with
    | [] => some []
    | [(some (some 0), .neg)] => (readWrites rest).map (false :: ·)
    | [(some (some 1), .neg)] => (readWrites rest).map (true :: ·)
    | _ => none
  | _ => none

def readLiteral (table : List (Key × Act)) : Option (List Bool) :=
  (readWrites table).map List.reverse

end PvsNP.NativeLiteralLoader


