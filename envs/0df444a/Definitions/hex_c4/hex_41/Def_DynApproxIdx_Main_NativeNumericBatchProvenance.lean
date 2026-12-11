-- Prove2me | Definitions.hex_c4.hex_41.Def_DynApproxIdx_Main_NativeNumericBatchProvenance
-- name    : DynApproxIdx_Main_NativeNumericBatchProvenance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:25:06.307233+00:00
-- url     : https://prove2.me/theorems/c441c7eb-fd35-530d-b9c7-e5cd8b5c39c7
-- title:
--   Preserve the exact old source footprint through a batch of signature lookups
-- statement:
--   Every reachable node below the batch allocator belonged to the original dictionary. Each new name allocates only in the contiguous fresh suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1c.hex_a4.Def_DynApproxIdx_Main_NativeNumericBatch
import Definitions.hex_76.hex_31.Def_DynApproxIdx_Main_NativeInternWithProvenance

namespace DynApproxIdx.Main.NativeNumericBatchProvenance
open RangeTree.RAM SignatureArena SignatureProvenance NativeNumericBatch NativeNumericFormation
open OrderedNameTable (Table count valid)
open NumericParsePass (Item pack)

def Spec : Prop :=
  (∀ (R B top q : ℕ) (width : ℕ→ℕ) (t : Table) (xs : List Item) (s : NatState),
    let N:=count t+xs.length
    B^3<R → B<R → 128 ≤ top → top+wordCharge N*xs.length<q → q+6*xs.length<R → N+1<R → valid t →
    (∀x∈xs,ready B x) → s.mem 1=B → s.mem 6=top → s.mem 59=q → s.mem 60=q+6*xs.length →
    optionPlaced B R top s 50 t → wordsAt s.mem q (records width xs) →
    ∃ (cost words : ℕ) (d : NatState),cost≤ stepCharge N*xs.length+1 ∧ words≤wordCharge N*xs.length ∧ BEval R fill s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 59=q+6*xs.length ∧
      optionPlaced B R (top+words) d 50 (pack t xs).2 ∧ valid (pack t xs).2 ∧ wordsAt d.mem q (named width t xs) ∧
      (∀j,j∈optional d 50 (pack t xs).2 → j < top → j∈optional s 50 t) ∧
      ∀ j,j∉fillRegs → (j<top ∨ top+words≤j) → (j<q ∨ q+6*xs.length≤j) → d.mem j=s.mem j) ∧ fill.room

end DynApproxIdx.Main.NativeNumericBatchProvenance


