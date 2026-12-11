-- Prove2me | Definitions.hex_a7.hex_86.Def_DynApproxIdx_Main_NativeErrataTerminalDestination
-- name    : DynApproxIdx_Main_NativeErrataTerminalDestination
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:46:55.61397+00:00
-- url     : https://prove2.me/theorems/a7866644-57bd-5737-91ee-c6587cdd6066
-- title:
--   Select and restore the row address for a terminal errata catalog
-- statement:
--   The machine computes the next searchable catalog address from the global row cursor and restores the original arena base after publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0b.hex_72.Def_DynApproxIdx_Main_NativeErrataSuffixHeader

namespace DynApproxIdx.Main.NativeErrataTerminalDestination
open RangeTree.RAM
open NativeErrataCallFrame (address)

def value := Expr.load (address 105)+2*(Expr.load (address 24))
def select := Cmd.store (address 29) value
def restore := NativeErrataSuffixHeader.copy 105 29

def Spec : Prop :=
  (∀ (R frame base count : ℕ) (s : NatState),128 ≤ frame → frame+106<R →
    base+2*count<R → s.mem 63=frame → s.mem (frame+105)=base → s.mem (frame+24)=count →
    ∃ d,BEval R select s 1 d ∧ d.mem (frame+29)=base+2*count ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠frame+29 → d.mem j=s.mem j) ∧
  (∀ (R frame base : ℕ) (s : NatState),128 ≤ frame → frame+106<R →
    base<R → s.mem 63=frame → s.mem (frame+105)=base →
    ∃ d,BEval R restore s 1 d ∧ d.mem (frame+29)=base ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠frame+29 → d.mem j=s.mem j) ∧ select.room ∧ restore.room
end DynApproxIdx.Main.NativeErrataTerminalDestination


