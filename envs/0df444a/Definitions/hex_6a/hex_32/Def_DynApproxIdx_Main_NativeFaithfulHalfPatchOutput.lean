-- Prove2me | Definitions.hex_6a.hex_32.Def_DynApproxIdx_Main_NativeFaithfulHalfPatchOutput
-- name    : DynApproxIdx_Main_NativeFaithfulHalfPatchOutput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T14:20:00.124709+00:00
-- url     : https://prove2.me/theorems/6a326ad3-c4d6-5b27-b31f-a0d18c5366dc
-- title:
--   Faithful rows for half-pass patch emission
-- statement:
--   The raw half-pass emitter produces rows whose names faithfully represent the compressed symbols when the old vocabulary is duplicate-free, the input IDs spell the edited word, the retained edge IDs match their symbols, and the packed output spell, width, and side-bit facts hold.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of local half-compression patch emission.

import Definitions.hex_fb.hex_63.Def_DynApproxIdx_Main_NativePatchEmissionOrigin
import Definitions.hex_41.hex_00.Def_DynApproxIdx_Main_NativeFaithfulNumericOutput

namespace DynApproxIdx.Main.NativeFaithfulHalfPatchOutput
open NumericParsePass NativeNumericFormation NativePatchEmission NativeFaithfulEntries
open NativeRunBoundaries NativeFaithfulExtend OrderedNameTable NativeReplacementTree

/-- Faithfulness of a half-pass patch's output rows follows directly from the raw local emitter.
The emitted word includes the retained edge representatives; those are precisely the symbols
that `halfLevel` needs to decide the two boundary pairs. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (S : Finset ParseSymbol) (a b : Edge) (xs : List ℕ)
    (t : Table) (L ss : List ParseSymbol) (left right : Option FragmentRow)
    (L' : List ParseSymbol) (side : ℕ → Bool) (width : ℕ → ℕ),
    op = FragmentPass.half S →
    L.Nodup → L'.Nodup → L <+: L' →
    spells L xs ss → edgeMatches L a left → edgeMatches L b right →
    (∀ i z,L[i]?=some z → (side i=true ↔ z∈S)) →
    models (pack t (items Pass.pairs side (narrow a b xs))).2 L' →
    spells L' (pack t (items Pass.pairs side (narrow a b xs))).1
      (LocalParseSplice.emit (FragmentPass.half S) left right ss) →
    (∀ i z,L'[i]?=some z → width i=z.spell.length) →
    (∀ i, i<L'.length → (side i=true ↔ NativeParseInfo.flag op (vocDec L' i)=1)) →
    ∀ r∈namedRows t (items Pass.pairs side (narrow a b xs)),
      leafOK op (vocDec L') (vocName L') (NativeReplacementTree.entry width side r)
end DynApproxIdx.Main.NativeFaithfulHalfPatchOutput


