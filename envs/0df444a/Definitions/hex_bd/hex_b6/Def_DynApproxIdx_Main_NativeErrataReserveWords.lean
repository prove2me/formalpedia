-- Prove2me | Definitions.hex_bd.hex_b6.Def_DynApproxIdx_Main_NativeErrataReserveWords
-- name    : DynApproxIdx_Main_NativeErrataReserveWords
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:59.777386+00:00
-- url     : https://prove2.me/theorems/bdb68ebb-5ed1-54b6-a347-5916a6a7788b
-- title:
--   Reserve a contiguous native reference interval
-- statement:
--   Reads the actual allocator cursor and advances it by the given physical span count, while preserving all unrelated cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeErrataReserveWords
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def cell := NativeErrataCallFrame.address 52
def program := cmds [.set 60 (.load cell),.store cell (reg 60+reg 9)]

def Spec : Prop :=
  (∀ (R frame cursor n : ℕ) (s : NatState),128 ≤ frame → frame+53 < R → 128 ≤ cursor → cursor+n < R →
    s.mem 63=frame → s.mem 9=n → s.mem (frame+52)=cursor →
    ∃ d,BEval R program s 2 d ∧ d.mem 60=cursor ∧ d.mem (frame+52)=cursor+n ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j≠60 → j≠frame+52 → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataReserveWords


