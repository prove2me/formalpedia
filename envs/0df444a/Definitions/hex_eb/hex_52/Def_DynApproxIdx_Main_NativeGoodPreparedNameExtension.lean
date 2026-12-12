-- Prove2me | Definitions.hex_eb.hex_52.Def_DynApproxIdx_Main_NativeGoodPreparedNameExtension
-- name    : DynApproxIdx_Main_NativeGoodPreparedNameExtension
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T10:59:42.090869+00:00
-- url     : https://prove2.me/theorems/eb521a3e-dd38-5932-9fb5-0579992e0673
-- title:
--   Canonical name extension for prepared edit buffers
-- statement:
--   Suppose a parse-level name map agrees with the canonical indices of the old letter vocabulary. Letter ingress appends new names to that vocabulary. Then there is a new canonical name map that preserves every old symbol's identifier, assigns the edited letter the identifier stored by ingress, and interprets both prepared edit buffers as source arrays over the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, connecting the stable parse dictionary to concrete prepared raw edit buffers.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodPreparedNameExtension
open NativeLetterIngress NativeStartEditDirectory NativeNumericFormation NativePatchRelay OrderedNameTable

/-- Extend a parse-level name map that is canonical on the old ingress vocabulary to the
post-ingress vocabulary. Existing names stay fixed, and the prepared old and new windows are
source arrays under the extended map. -/
def Spec : Prop :=
  ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol)
    (names : ParseSymbol → ℕ),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T s u d words L' →
    (∀ x ∈ L, names x = L.idxOf x) →
    ∃ names' : ParseSymbol → ℕ,
      (∀ x ∈ L, names' x = names x) ∧
      (∀ x ∈ L', names' x = L'.idxOf x) ∧
      (let char := ParseSymbol.letter (editLetter e T i)
       names' char = u.mem 56 ∧
       wordsAt d.mem bo (source (spelling L') (fun _ => false)
         (List.map names' (List.replicate e.oldLength char))) ∧
       wordsAt d.mem bn (source (spelling L') (fun _ => false)
         (List.map names' (List.replicate e.newLength char))) )

end DynApproxIdx.Main.NativeGoodPreparedNameExtension


