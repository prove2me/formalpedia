-- Prove2me | Definitions.hex_0b.hex_72.Def_DynApproxIdx_Main_NativeErrataSuffixHeader
-- name    : DynApproxIdx_Main_NativeErrataSuffixHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:54:25.995942+00:00
-- url     : https://prove2.me/theorems/0b7273db-b851-5f14-898b-2d9dc2fa6bf0
-- title:
--   Bind the physical suffix bank to the symbol traversal
-- statement:
--   The machine records the configured symbol arena and actual suffix count and reads the allocated reference bank into the live header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeErrataSuffixHeader
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def copy (src dst : ℕ) :=
  Cmd.store (NativeErrataCallFrame.address dst) (.load (NativeErrataCallFrame.address src))
def program := Cmd.seq (copy 39 32) (.seq (NativeErrataCallFrame.save 34 [9]) (copy 17 41))
def Outside (frame j : ℕ) := j≠frame+32 ∧ j≠frame+34 ∧ j≠frame+41

def Spec : Prop :=
  (∀ (R frame g n links : ℕ) (s : NatState),128 ≤ frame → frame+42<R → g<R → n<R → links<R →
    s.mem 63=frame → s.mem (frame+39)=g → s.mem 9=n → s.mem (frame+17)=links →
    ∃ d,BEval R program s 3 d ∧ d.mem 63=frame ∧ d.mem (frame+32)=g ∧ d.mem (frame+34)=n ∧
      d.mem (frame+41)=links ∧ d.input=s.input ∧ d.output=s.output ∧ (∀j,Outside frame j → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeErrataSuffixHeader


