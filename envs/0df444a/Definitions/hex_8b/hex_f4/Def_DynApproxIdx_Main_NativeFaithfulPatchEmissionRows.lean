-- Prove2me | Definitions.hex_8b.hex_f4.Def_DynApproxIdx_Main_NativeFaithfulPatchEmissionRows
-- name    : DynApproxIdx_Main_NativeFaithfulPatchEmissionRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T14:50:08.11837+00:00
-- url     : https://prove2.me/theorems/8bf40590-3250-5cc7-80f5-805c4a92e8ba
-- title:
--   Faithfulness of rows emitted by either parse pass
-- statement:
--   For either run compression or half compression, if the existing vocabulary is faithfully named, the edited IDs spell their symbols, retained boundary IDs match their stored rows, and the emitter's packed output has the expected model, spelling, widths, and side flags, every emitted row is faithful.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithful dictionary rows after local patch emission.

import Definitions.hex_13.hex_79.Def_DynApproxIdx_Main_NativeFaithfulRunPatchOutput
import Definitions.hex_6a.hex_32.Def_DynApproxIdx_Main_NativeFaithfulHalfPatchOutput

namespace DynApproxIdx.Main.NativeFaithfulPatchEmissionRows
open NativePatchEmission NativeFaithfulEntries NativeReplacementTree
open NumericParsePass NativeNumericFormation NativeRunBoundaries OrderedNameTable NativeFaithfulExtend

/-- The semantic output of the raw patch emitter is enough to show that each emitted replacement
row faithfully represents its target symbol. The run and half-pass cases use their respective
boundary expansion laws. -/
def Spec : Prop :=
  ∀ (mode : Pass) (S : Finset ParseSymbol) (a b : Edge) (xs : List ℕ)
    (t : Table) (L ss : List ParseSymbol) (left right : Option FragmentRow)
    (L' : List ParseSymbol) (side : ℕ → Bool) (width : ℕ → ℕ),
    models t L → L.Nodup → L'.Nodup → L <+: L' →
    spells L xs ss → edgeMatches L a left → edgeMatches L b right →
    (mode = Pass.pairs → ∀ i z, L[i]? = some z → (side i = true ↔ z ∈ S)) →
    models (pack t (items mode side (logical mode a b xs))).2 L' →
    spells L' (pack t (items mode side (logical mode a b xs))).1
      (LocalParseSplice.emit (op mode S) left right ss) →
    (∀ i z, L'[i]? = some z → width i = z.spell.length) →
    (∀ i, i < L'.length → (side i = true ↔ NativeParseInfo.flag (op mode S) (vocDec L' i) = 1)) →
    ∀ r ∈ namedRows t (items mode side (logical mode a b xs)),
      leafOK (op mode S) (vocDec L') (vocName L') (NativeReplacementTree.entry width side r)
end DynApproxIdx.Main.NativeFaithfulPatchEmissionRows


