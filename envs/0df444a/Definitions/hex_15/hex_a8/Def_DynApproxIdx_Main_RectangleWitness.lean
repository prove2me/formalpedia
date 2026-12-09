-- Prove2me | Definitions.hex_15.hex_a8.Def_DynApproxIdx_Main_RectangleWitness
-- name    : DynApproxIdx_Main_RectangleWitness
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:13:02.498313+00:00
-- url     : https://prove2.me/theorems/15a81633-64da-50eb-9f6e-0c8ce62e9d26
-- title:
--   One live witness per canonical range-tree catalog
-- statement:
--   A relocatable word-RAM query on the maintained two-level range tree returns at most twice its height in live identifiers. Every returned identifier lies in the rectangle, and a nonempty rectangle supplies a witness. Runtime is quadratic in the tree height regardless of the total number of matches. The maintained data, coin cursor and input boundary have concrete execution guarantees.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, selecting a single live anchor without enumerating every match.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
namespace DynApproxIdx.Main.RectangleWitness
open RangeTree RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Only the least live y-slot at or above the lower cut can supply the
first witness in a catalog. Its identifier stays in register 45 encoded by one. -/
def candidate : Cmd :=
  .ifLt 0 (reg 45) (cmds [
    .set 46 (reg 45-1),
    .ifLt (reg 54) (table 1 0 0 (reg 46)) .skip (.write (reg 46))]) .skip

def node : Cmd :=
  cmds [.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)),
    lowerBound (reg 14) (reg 53) (fun s => table 1 0 0 (table 3 (reg 12) (reg 13) s)),
    .set 26 (reg 28), seekSlot true,
    .ifLt (reg 27) (reg 14) (cmds [.set 45 (table 3 (reg 12) (reg 13) (reg 27)+1), candidate]) .skip]

def peel (r : ℕ) (idx : Expr) := Cmd.ifLt 0 (reg r%2) (cmds [.set 13 idx,node]) .skip

def visit := Cmd.whileLt (reg 55) (reg 56) (cmds [peel 55 (reg 55),peel 56 (reg 56-1),
  .set 55 ((reg 55+1)/2),.set 56 (reg 56/2),incr 12,.set 8 (2*reg 8)])

/-- Query coordinates are read into registers 51 through 54. At most one
stable identifier is written for each canonical x-node. -/
def query := cmds [.read 51,.read 52,.read 53,.read 54,
  lowerBound (reg 4) (reg 51) (fun j => table 0 0 0 (table 3 0 j 0)),.set 55 (reg 28),
  lowerBound (reg 4) (reg 52+1) (fun j => table 0 0 0 (table 3 0 j 0)),.set 56 (reg 28),
  .set 12 0,.set 8 1,visit]

def Samples (out : List ℕ) (P : ℕ → Prop) : Prop :=
  (∀ i ∈ out, P i) ∧ ((∃ i, P i) → out ≠ [])
end DynApproxIdx.Main.RectangleWitness


