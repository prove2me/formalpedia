-- Prove2me | Definitions.hex_ff.hex_87.Def_DynApproxIdx_Main_NativeErrataWithFrame
-- name    : DynApproxIdx_Main_NativeErrataWithFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:36:07.480998+00:00
-- url     : https://prove2.me/theorems/ff87c7b0-8121-541f-aa45-d0adbbcca08d
-- title:
--   Store and restore a physical caller frame across native fragments
-- statement:
--   The direct heap spill permits a caller to recover its active frame after a verified fragment that only exposes a heap frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeErrataWithFrame
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def save (cell : ℕ) := Cmd.store (.lit cell) (reg 63)
def recover (cell : ℕ) := Cmd.set 63 (.load (.lit cell))
def program (cell : ℕ) (body : Cmd) := Cmd.seq (save cell) (.seq body (recover cell))

def Spec : Prop :=
  (∀ (R cell ptr : ℕ) (s : NatState),128 ≤ cell → cell < R → ptr < R → s.mem 63=ptr →
    ∃ d,BEval R (save cell) s 1 d ∧ d.mem cell=ptr ∧ d.mem 63=ptr ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠cell → d.mem j=s.mem j) ∧
  (∀ (R cell ptr : ℕ) (s : NatState),128 ≤ cell → cell < R → ptr < R → s.mem cell=ptr →
    ∃ d,BEval R (recover cell) s 1 d ∧ d.mem 63=ptr ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠63 → d.mem j=s.mem j) ∧
  ∀ cell body,body.room → (program cell body).room
end DynApproxIdx.Main.NativeErrataWithFrame


