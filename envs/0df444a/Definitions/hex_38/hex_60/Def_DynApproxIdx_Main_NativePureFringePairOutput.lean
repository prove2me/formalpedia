-- Prove2me | Definitions.hex_38.hex_60.Def_DynApproxIdx_Main_NativePureFringePairOutput
-- name    : DynApproxIdx_Main_NativePureFringePairOutput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:00:30.348881+00:00
-- url     : https://prove2.me/theorems/3860343d-fbd4-5cf1-a04e-12430631fb59
-- title:
--   Recover the full pair output interface from the two measured compression results
-- statement:
--   The two semantic compressed results and their exact descriptors establish the combined view and its published bounds using only the two job descriptions and the canonical table model.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_14.hex_72.Def_DynApproxIdx_Main_NativeFringeSlabPlacement
import Definitions.hex_33.hex_62.Def_DynApproxIdx_Main_NativeFringePartitionAgreement

namespace DynApproxIdx.Main.NativePureFringePairOutput
open RangeTree.RAM NumericParsePass NativeNumericBatch NativeSubstringArmExecution NativeSubstringJobPair
open NativeFringeLayerController NativeFringeSlabPlacement

def Spec := ∀ (R wl wr start x y : ℕ) (b : Batch) (u d : NatState) (L L' : List ParseSymbol),
  b.layout R → models b.left.job.t b.left.vocab →
  (∀x∈b.left.job.plan.items,0<x.2) → (∀x∈b.right.job.plan.items,0<x.2) →
  let next:=advance b.right (pack b.left.job.t b.left.job.rows).2 L (b.left.job.top+wl) start
  b.left.output R wl L u → start=u.mem 61 → next.output R wr L' d →
  d.mem (b.left.header+9)=start → d.mem (b.left.header+10)=b.left.job.rows.length →
  NativeNumericFormation.wordsAt d.mem start (named b.left.job.w b.left.job.t b.left.job.rows) →
  let l:=slab b.left start
  let r:=slab next (d.mem 61)
  Outputs b.left b.left.job.top (wl+wr) R ⟨b.left.target,x,y,b.right.target⟩ d L' (pack next.job.t next.job.rows).2 l r ∧
  Within b.left l ∧ Within b.left r ∧ L'.length≤b.left.vocab.length+b.n
end DynApproxIdx.Main.NativePureFringePairOutput


