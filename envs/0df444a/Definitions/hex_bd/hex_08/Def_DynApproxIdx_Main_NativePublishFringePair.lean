-- Prove2me | Definitions.hex_bd.hex_08.Def_DynApproxIdx_Main_NativePublishFringePair
-- name    : DynApproxIdx_Main_NativePublishFringePair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:00:17.244731+00:00
-- url     : https://prove2.me/theorems/bd085e0a-c8c9-5fb5-bbe1-2b119764e6b4
-- title:
--   Publish both sampled fringe outputs in the shared substring header
-- statement:
--   From both physical arm results derive the ordered output view, exact slab bounds and header fields, final dictionary placement, and coverage of new identifiers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_14.hex_72.Def_DynApproxIdx_Main_NativeFringeSlabPlacement
import Definitions.hex_33.hex_62.Def_DynApproxIdx_Main_NativeFringePartitionAgreement

namespace DynApproxIdx.Main.NativePublishFringePair
open RangeTree.RAM NumericParsePass NativeNumericBatch NativeSubstringArmExecution NativeSubstringJobPair
open NativeFringeLayerController NativeFringeSlabPlacement

def Spec := ∀ (R wl wr start x y : ℕ) (b : Batch) (s u d : NatState) (L L' : List ParseSymbol),
  b.ready R s →
  let next:=advance b.right (pack b.left.job.t b.left.job.rows).2 L (b.left.job.top+wl) start
  b.left.output R wl L u → start=u.mem 61 → next.output R wr L' d →
  d.mem (b.left.header+9)=start → d.mem (b.left.header+10)=b.left.job.rows.length →
  NativeNumericFormation.wordsAt d.mem start (named b.left.job.w b.left.job.t b.left.job.rows) →
  let l:=slab b.left start
  let r:=slab next (d.mem 61)
  Outputs b.left b.left.job.top (wl+wr) R ⟨b.left.target,x,y,b.right.target⟩ d L' (pack next.job.t next.job.rows).2 l r ∧
  Within b.left l ∧ Within b.left r ∧ L'.length≤b.left.vocab.length+b.n
end DynApproxIdx.Main.NativePublishFringePair


