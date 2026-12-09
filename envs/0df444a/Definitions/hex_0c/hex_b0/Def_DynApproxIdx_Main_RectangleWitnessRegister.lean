-- Prove2me | Definitions.hex_0c.hex_b0.Def_DynApproxIdx_Main_RectangleWitnessRegister
-- name    : DynApproxIdx_Main_RectangleWitnessRegister
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:14:35.921372+00:00
-- url     : https://prove2.me/theorems/0cb0c108-07bb-53ca-b054-10f85936aa58
-- title:
--   Silent range-tree query command with a single optional stable identifier
-- statement:
--   A caller supplies four coordinates in registers 51 through 54. On return register 57 is zero exactly when the live rectangle is empty and otherwise contains one plus a live point identifier in the rectangle. All external input, output, heap words, and random-word position are preserved. Concrete ticks are quadratic in the primary tree height independently of the number of matches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, selecting a single live anchor without enumerating every match.

import Definitions.hex_15.hex_a8.Def_DynApproxIdx_Main_RectangleWitness
namespace DynApproxIdx.Main.RectangleWitness
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Isolate the register reserved for the last emitted stable identifier.
Every indirect read in these range-tree queries uses the external table. -/
def tableAddress : Expr → Bool
  | .bin .add (.lit n) _ => 128≤n
  | _ => false

def separate : Expr → Bool
  | .lit _ => true
  | .reg r => r != 57
  | .load e => tableAddress e && separate e
  | .bin _ a b => separate a && separate b

def allowed : Cmd → Bool
  | .skip => true
  | .read r => r != 57
  | .set r e => r != 57 && separate e
  | .write e => separate e
  | .store _ _ => false
  | .seq x y => allowed x && allowed y
  | .ifLt a b x y => separate a && separate b && allowed x && allowed y
  | .whileLt a b x => separate a && separate b && allowed x

/-- Replace a write by setting register 57 to the identifier plus one. -/
def capture : Cmd → Cmd
  | .write e => .set 57 (e+1)
  | .seq x y => .seq (capture x) (capture y)
  | .ifLt a b x y => .ifLt a b (capture x) (capture y)
  | .whileLt a b x => .whileLt a b (capture x)
  | c => c

/-- The caller passes the four bounds in registers 51 through 54. -/
def fromRegisters := cmds [
  lowerBound (reg 4) (reg 51) (fun j => table 0 0 0 (table 3 0 j 0)),.set 55 (reg 28),
  lowerBound (reg 4) (reg 52+1) (fun j => table 0 0 0 (table 3 0 j 0)),.set 56 (reg 28),
  .set 12 0,.set 8 1,visit]
def localQuery := Cmd.seq (.set 57 0) (capture fromRegisters)

def lastWord (xs : List ℕ) := ((xs.getLast?).map Nat.succ).getD 0

def shadow (base : List ℕ) (s : NatState) : NatState :=
  {s.put 57 (lastWord (s.output.drop base.length)) with output:=base}
end DynApproxIdx.Main.RectangleWitness


