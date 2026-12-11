-- Prove2me | Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries
-- name    : DynApproxIdx_Main_NativeFaithfulEntries
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:10:57.203315+00:00
-- url     : https://prove2.me/theorems/0b0f14be-6d17-52a0-bd59-4cc108435d57
-- title:
--   Faithful parse contexts entry by entry
-- statement:
--   The faithfulness of the parse contexts of a level's dictionary tree holds exactly when every entry of the flattened dictionary satisfies the entry condition: its name is fixed by the decoder and namer, its width record matches the spelling length, and its flag matches the parse flag.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeFaithfulEntries

/-- The faithfulness condition of one dictionary entry `(key, id)`. -/
def leafOK (op : FragmentPass) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (e : OrderedNameTable.Entry) : Prop :=
  let row:=MeasuredSpliceCompanion.decode e.1
  name (dec e.2)=e.2 ∧ row.1*row.2=(dec e.2).spell.length ∧
    (NativeOrderedLookup.parts e.1).1-1=NativeParseInfo.flag op (dec e.2)

/-- A level's dictionary has faithful parse contexts exactly when each of its entries does. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (x : OrderedNameTable.Table),
    (∀ t∈x,PreparedParseContexts.faithful op dec name (SignatureArena.encode t)) ↔
      ∀ e∈MeasuredSequence.flatten x,leafOK op dec name e
end DynApproxIdx.Main.NativeFaithfulEntries


