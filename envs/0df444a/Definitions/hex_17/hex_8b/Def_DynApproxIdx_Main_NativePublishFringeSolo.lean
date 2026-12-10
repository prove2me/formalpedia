-- Prove2me | Definitions.hex_17.hex_8b.Def_DynApproxIdx_Main_NativePublishFringeSolo
-- name    : DynApproxIdx_Main_NativePublishFringeSolo
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:01:27.781746+00:00
-- url     : https://prove2.me/theorems/178b647a-8c9a-5b93-ae91-2ca114112056
-- title:
--   Normalize the collapsed one-arm substring header
-- statement:
--   When the shared interior is exhausted, a three-store command presents the single descriptor slab as the left fringe and gives the right fringe zero length. It preserves the associated dictionary and complete slab.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_bd.hex_08.Def_DynApproxIdx_Main_NativePublishFringePair
import Definitions.hex_ab.hex_26.Def_DynApproxIdx_Main_NativeRunSampledArmFrame

namespace DynApproxIdx.Main.NativePublishFringeSolo
open RangeTree.RAM NumericParsePass NativeNumericBatch NativeSubstringArmExecution
open NativeFringeLayerController NativeFringeSlabPlacement

def Spec := (∀ (R words : ℕ) (a : Invocation) (s z : NatState) (L : List ParseSymbol),
  a.ready R s → a.job.top+words≤a.header → a.header+11<R → z.mem 63=a.header → a.output R words L z →
  ∃ (d : NatState),
    BEval R onlyLeft z 3 d ∧
    Outputs a a.job.top words R ⟨a.target,0,0,[]⟩ d L (pack a.job.t a.job.rows).2 (slab a (z.mem 61)) (blank (z.mem 61)) ∧
    Within a (slab a (z.mem 61)) ∧ Within a (blank (z.mem 61)) ∧ L.length ≤ a.vocab.length+a.job.n ∧
    d.input=z.input ∧ d.output=z.output ∧ ∀i,i≠a.header+8 → i≠a.header+9 → i≠a.header+10 → d.mem i=z.mem i) ∧ onlyLeft.room
end DynApproxIdx.Main.NativePublishFringeSolo


