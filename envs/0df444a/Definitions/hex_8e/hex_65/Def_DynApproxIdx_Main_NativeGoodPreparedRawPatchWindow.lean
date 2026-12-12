-- Prove2me | Definitions.hex_8e.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedRawPatchWindow
-- name    : DynApproxIdx_Main_NativeGoodPreparedRawPatchWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T09:52:35.664955+00:00
-- url     : https://prove2.me/theorems/8e655922-46c8-55a5-bbf8-b72ca32b5b1a
-- title:
--   Physical encoding of a prepared one-letter edit window
-- statement:
--   For insertion or deletion of one character, the prepared old and new windows have lengths 0 and 1 in some order. The nonempty window stores the character identifier with unit width and a zero side bit at each position, while the buffers continue to represent the exact semantic edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, describing the prepared letter ingress buffers used by the first parse repair.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodPreparedRawPatchWindow
open NativeLetterIngress NativeStartEditDirectory NativePatchRelay NativeNumericFormation
open LocalParseSplice

/-- The ingress preparation encodes the one-letter edit window as repeated triples
`[identifier, 1, 0]`. Exactly one of the old and new windows is empty. -/
def Spec : Prop :=
  ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T s u d words L' →
      let id := u.mem 56
      let char := editLetter e T i
      L'[id]? = some (ParseSymbol.letter char) ∧
      spelling L' id = 1 ∧
      wordsAt d.mem bo (List.flatten (List.replicate e.oldLength [id, 1, 0])) ∧
      wordsAt d.mem bn (List.flatten (List.replicate e.newLength [id, 1, 0])) ∧
      e.oldLength + e.newLength = 1 ∧
      (e.oldLength = 0 ∨ e.newLength = 0) ∧
      applies (Cut e i char) (T.map ParseSymbol.letter)
        (((e.operation i).apply T).map ParseSymbol.letter)

end DynApproxIdx.Main.NativeGoodPreparedRawPatchWindow


