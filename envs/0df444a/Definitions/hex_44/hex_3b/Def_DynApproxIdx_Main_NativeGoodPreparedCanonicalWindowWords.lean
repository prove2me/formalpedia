-- Prove2me | Definitions.hex_44.hex_3b.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalWindowWords
-- name    : DynApproxIdx_Main_NativeGoodPreparedCanonicalWindowWords
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T10:42:03.026277+00:00
-- url     : https://prove2.me/theorems/443b0ebe-1e66-54c5-be7e-3c9dcc36ddf5
-- title:
--   Canonical names for prepared parse windows
-- statement:
--   The letter ingress vocabulary is duplicate-free and records the edited letter at its assigned identifier. Naming each parse symbol by its position in that vocabulary makes the prepared old and new RAM windows exactly the corresponding numeric parser source arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, deriving a canonical identifier interpretation for prepared edit windows.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodPreparedCanonicalWindowWords
open NativeLetterIngress NativeStartEditDirectory NativePatchRelay NativeNumericFormation
open OrderedNameTable LocalParseSplice

/-- The ingress vocabulary is duplicate-free and records the edited letter at its assigned
identifier. Consequently, indexing each parse symbol by its position in that vocabulary makes
the prepared old and new RAM buffers the corresponding numeric source arrays. -/
def Spec : Prop :=
  ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T s u d words L' →
      let char := ParseSymbol.letter (editLetter e T i)
      wordsAt d.mem bo (source (spelling L') (fun _ => false)
        (List.map (fun x => L'.idxOf x) (List.replicate e.oldLength char))) ∧
      wordsAt d.mem bn (source (spelling L') (fun _ => false)
        (List.map (fun x => L'.idxOf x) (List.replicate e.newLength char)))

end DynApproxIdx.Main.NativeGoodPreparedCanonicalWindowWords


