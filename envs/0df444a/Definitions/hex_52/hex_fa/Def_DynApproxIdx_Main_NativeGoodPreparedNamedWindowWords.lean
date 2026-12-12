-- Prove2me | Definitions.hex_52.hex_fa.Def_DynApproxIdx_Main_NativeGoodPreparedNamedWindowWords
-- name    : DynApproxIdx_Main_NativeGoodPreparedNamedWindowWords
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T10:21:17.721844+00:00
-- url     : https://prove2.me/theorems/52fa8829-6cca-5951-9391-aaba1ab38aff
-- title:
--   Named prepared parse window source words
-- statement:
--   When the parse-level name of the edited letter is the identifier installed by raw letter ingress, the prepared old and new RAM windows are exactly the numeric source arrays for their symbol windows, using the ingress spelling widths and zero side bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, bridging raw edit buffers to parser source words under explicit identifier alignment.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodPreparedNamedWindowWords
open NativeLetterIngress NativeStartEditDirectory NativePatchRelay NativeNumericFormation
open OrderedNameTable LocalParseSplice

/-- If the parse-level name map agrees with the identifier assigned by letter ingress,
the prepared old and new RAM buffers are the numeric source arrays for the corresponding
symbol windows. -/
def Spec : Prop :=
  ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T s u d words L' →
    ∀ (name : ParseSymbol → ℕ),
      name (ParseSymbol.letter (editLetter e T i)) = u.mem 56 →
      wordsAt d.mem bo (source (spelling L') (fun _ => false)
        (List.map name (List.replicate e.oldLength (ParseSymbol.letter (editLetter e T i))))) ∧
      wordsAt d.mem bn (source (spelling L') (fun _ => false)
        (List.map name (List.replicate e.newLength (ParseSymbol.letter (editLetter e T i)))))

end DynApproxIdx.Main.NativeGoodPreparedNamedWindowWords


