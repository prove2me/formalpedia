-- Prove2me | Definitions.hex_13.hex_79.Def_DynApproxIdx_Main_NativeFaithfulRunPatchOutput
-- name    : DynApproxIdx_Main_NativeFaithfulRunPatchOutput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T14:41:16.123363+00:00
-- url     : https://prove2.me/theorems/13790230-1c36-57f5-97ea-3a4ac50fae97
-- title:
--   Faithful rows for run-pass patch emission
-- statement:
--   The raw run-pass emitter produces rows whose names faithfully represent compressed symbols when boundary IDs match their retained runs, the input IDs spell the edited word, and the packed output spell, width, and side-bit facts hold.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of local run-compression patch emission.

import Definitions.hex_fb.hex_63.Def_DynApproxIdx_Main_NativePatchEmissionOrigin
import Definitions.hex_41.hex_00.Def_DynApproxIdx_Main_NativeFaithfulNumericOutput

namespace DynApproxIdx.Main.NativeFaithfulRunPatchOutput
open NumericParsePass NativeNumericFormation NativePatchEmission NativeFaithfulEntries
open NativeRunBoundaries OrderedNameTable NativeReplacementTree NativeFaithfulExtend

/-- Faithfulness of run-pass patch output follows from its interned emission facts. The two
retained boundary runs contribute their full multiplicities to the run-level input, while the
RAM emitter updates only the corresponding packed run rows. -/
def Spec : Prop :=
  ∀ (a b : Edge) (xs : List ℕ)
    (t : Table) (L ss : List ParseSymbol) (left right : Option FragmentRow)
    (L' : List ParseSymbol) (side : ℕ → Bool) (width : ℕ → ℕ),
    L.Nodup → L'.Nodup → L <+: L' →
    spells L xs ss → edgeMatches L a left → edgeMatches L b right →
    models (pack t (items Pass.runs side (expanded a b xs))).2 L' →
    spells L' (pack t (items Pass.runs side (expanded a b xs))).1
      (LocalParseSplice.emit FragmentPass.runs left right ss) →
    (∀ i z,L'[i]?=some z → width i=z.spell.length) →
    (∀ i, i<L'.length → (side i=true ↔ NativeParseInfo.flag FragmentPass.runs (vocDec L' i)=1)) →
    ∀ r∈namedRows t (items Pass.runs side (expanded a b xs)),
      leafOK FragmentPass.runs (vocDec L') (vocName L') (NativeReplacementTree.entry width side r)
end DynApproxIdx.Main.NativeFaithfulRunPatchOutput


