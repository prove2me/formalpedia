-- Prove2me | Definitions.hex_41.hex_00.Def_DynApproxIdx_Main_NativeFaithfulNumericOutput
-- name    : DynApproxIdx_Main_NativeFaithfulNumericOutput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T14:03:48.501267+00:00
-- url     : https://prove2.me/theorems/41007405-6d91-5cb7-9e59-b508f5a1f57e
-- title:
--   Faithfulness of numeric pass output rows
-- statement:
--   If the input vocabulary is duplicate-free, the numeric pass items represent the input symbols, and the output vocabulary extends it, then the packed output rows are faithful whenever output IDs spell the compressed symbols, referenced widths match spelling lengths, and sampled side bits agree with parse flags.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; row faithfulness for run and half-compression dictionary emission.

import Definitions.hex_e5.hex_7d.Def_DynApproxIdx_Main_NativeFaithfulPackedRows
import Definitions.hex_4c.hex_9f.Def_DynApproxIdx_Main_NativeParseItemsDecode

namespace DynApproxIdx.Main.NativeFaithfulNumericOutput
open NumericParsePass NativeNumericFormation NativeInternedParsePass NativeFaithfulPackedRows
open OrderedNameTable NativeFaithfulExtend NativeFaithfulEntries NativeReplacementTree

/-- Faithfulness of all table rows emitted by one numeric run/half pass follows from the input
symbol map, the interned output vocabulary, its widths, and the sampled side bits. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (L L' : List ParseSymbol) (t : Table) (S : Finset ParseSymbol)
    (side : ℕ→Bool) (ids : List ℕ) (ss : List ParseSymbol) (width : ℕ→ℕ),
    L.Nodup → L'.Nodup → L <+: L' → spells L ids ss →
    (NativeParseInfo.kind op=Pass.pairs → ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) →
    models (pack t (items (NativeParseInfo.kind op) side ids)).2 L' →
    spells L' (pack t (items (NativeParseInfo.kind op) side ids)).1 (symbols (NativeParseInfo.kind op) S ss) →
    (∀ i a,L'[i]?=some a → width i=a.spell.length) →
    (∀ i, i<L'.length → (side i=true ↔ NativeParseInfo.flag op (vocDec L' i)=1)) →
    ∀ r∈namedRows t (items (NativeParseInfo.kind op) side ids),
      leafOK op (vocDec L') (vocName L') (entry width side r)
end DynApproxIdx.Main.NativeFaithfulNumericOutput


