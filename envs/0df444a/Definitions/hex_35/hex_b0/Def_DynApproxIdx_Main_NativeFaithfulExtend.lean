-- Prove2me | Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend
-- name    : DynApproxIdx_Main_NativeFaithfulExtend
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:13:27.455567+00:00
-- url     : https://prove2.me/theorems/35b0f54c-601e-54e5-b989-0ebd18d3f4e5
-- title:
--   Faithful entries stay faithful when the vocabulary grows
-- statement:
--   With the decoder and namer read from a vocabulary list, entries that are faithful and name symbols of the vocabulary stay faithful for every duplicate-free extension of the vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries

namespace DynApproxIdx.Main.NativeFaithfulExtend
open NativeFaithfulEntries (leafOK)

/-- The decoder of a vocabulary: the symbol with a given index. -/
def vocDec (L : List ParseSymbol) (id : ℕ) : ParseSymbol := (L[id]?).getD (.letter 0)
/-- The namer of a vocabulary: the first index of a symbol. -/
def vocName (L : List ParseSymbol) (s : ParseSymbol) : ℕ := L.idxOf s

/-- Entries that are faithful for a vocabulary and name symbols of it stay faithful when the
vocabulary grows to a duplicate-free extension. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (L L' : List ParseSymbol) (es : List OrderedNameTable.Entry),
    L <+: L' → L'.Nodup → (∀ e∈es,e.2 < L.length) → (∀ e∈es,leafOK op (vocDec L) (vocName L) e) →
    ∀ e∈es,leafOK op (vocDec L') (vocName L') e
end DynApproxIdx.Main.NativeFaithfulExtend


