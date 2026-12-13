-- Prove2me | Definitions.hex_c4.hex_69.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabulary
-- name    : DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabulary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T12:30:33.861909+00:00
-- url     : https://prove2.me/theorems/c46914ee-e3b4-58fa-aeef-88d715f75f88
-- title:
--   Canonical parse contexts remain inside an extended vocabulary
-- statement:
--   For a modeled parse tree whose identifiers belong to an older symbol vocabulary, extend that vocabulary by a prefix extension. If the stored parse sequence is decoded using the extended vocabulary and edge names are its canonical indices, each symbol selected at the left or right parse context is present at the corresponding index of the extended vocabulary. This supplies the vocabulary-membership condition for a prepared patch layout.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale parse-level update construction in Sections 3 and 9; formal vocabulary and parse-context bridge.

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabulary
open NativeEditFringes DualPatchFringes OrderedNameTable SignatureArena
open NativeGoodPreparedDecoderRebase NativeFaithfulExtend NumericParsePass NativeRunBoundaries

/-- A modeled parse tree uses identifiers from its old vocabulary. Under the extended canonical
decoder, every symbol selected at either parse-context edge remains present in the new vocabulary,
so its canonical identifier indexes that symbol. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (x : OrderedNameTable.Table)
    (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (L L' : List ParseSymbol) (i : ℕ),
    NumericParsePass.models x L → L <+: L' →
    decode = NativeFaithfulExtend.vocDec L' →
    name = NativeFaithfulExtend.vocName L' →
    ∀ id, id ∈ one
      (NativeEditFringes.left op name
        ((NativeEditFringes.sequence decode (DualPatchFringes.form x)).take i)) ++
      one (NativeEditFringes.right op name
        ((NativeEditFringes.sequence decode (DualPatchFringes.form x)).drop i)) →
      ∃ z, L'[id]? = some z

end DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabulary


