-- Prove2me | Definitions.hex_cc.hex_a4.Def_DynApproxIdx_Main_NativeErrataDepthPassSetup
-- name    : DynApproxIdx_Main_NativeErrataDepthPassSetup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:45:01.97221+00:00
-- url     : https://prove2.me/theorems/cca4e635-bad0-5ea6-bd9d-c014280aa47c
-- title:
--   Initialize the native depth bucket pass from its packed routing output
-- statement:
--   Computes the physical routing table and rank-bank arguments and reads the actual weighted bucket count from the stored root job.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8f.hex_ba.Def_DynApproxIdx_Main_NativeErrataBucketPass
import Definitions.hex_09.hex_e4.Def_DynApproxIdx_Main_NativePackedSymbolRouting
import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog

namespace DynApproxIdx.Main.NativeErrataDepthPassSetup
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value)
open NativeErrataBucketPassStep (Cursor)
open NativePackedSymbolRouting (arenaEnd buckets projection queue nodes)
open WeightedGroups (Item)
open NativeErrataRoutingBuild (Job)

def address (factor : ℕ) := reg 6+36+Expr.lit factor*reg 15
def install := cmds [.set 40 (address 4),.set 41 0,.set 42 (address 3),.set 43 (value 13),
  .set 44 (.load (address 7+1))]
def program := Cmd.seq (NativeErrataCallFrame.restore 32 [6])
  (.seq (NativeErrataCallFrame.restore 34 [15]) install)

def Spec : Prop :=
  (∀ (R frame g n bank : ℕ) (bs : List Item) (trace : List Job) (s : NatState),
    128 ≤ frame → frame+35 < R → 128 ≤ g → arenaEnd g n < R → bank < R → bs.length < R →
    s.mem 63=frame → s.mem (frame+32)=g → s.mem (frame+34)=n → s.mem (g+13)=bank →
    NativeErrataRoutingLog.Visits (projection g n) bs
      [(NativeErrataRoutingBuild.rootTask bs (nodes g n),NativeErrataRoutingBuild.target bs)] trace →
    wordsAt s.mem (queue g n) (NativeErrataRoutingBuild.data trace) →
    ∃ d,BEval R program s 7 d ∧ Cursor frame (buckets g n) 0 (projection g n) bank bs.length d ∧ d.mem 6=g ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,128 ≤ j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataDepthPassSetup


