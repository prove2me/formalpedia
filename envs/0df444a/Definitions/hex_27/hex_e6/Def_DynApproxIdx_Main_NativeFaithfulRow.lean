-- Prove2me | Definitions.hex_27.hex_e6.Def_DynApproxIdx_Main_NativeFaithfulRow
-- name    : DynApproxIdx_Main_NativeFaithfulRow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:28:51.757815+00:00
-- url     : https://prove2.me/theorems/27e64b69-efad-5f70-986a-47c99098ad6c
-- title:
--   Faithfulness of one emitted row
-- statement:
--   For a duplicate-free vocabulary, an emitted row of the replacement dictionary has a faithful entry when its name decodes to the symbol its item stands for, the width plane holds the spelling lengths of the names the item refers to, and its side bit is the parse flag of its symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeFaithfulRow
open NativeFaithfulEntries (leafOK)
open NativeFaithfulExtend (vocDec vocName)
open NativeReplacementTree (Row entry)
open NumericParsePass (Item)

/-- The symbol an emitted item stands for, given the decoder of its children. -/
def symOf (dec : ℕ → ParseSymbol) : Item → ParseSymbol
  | .keep i => dec i
  | .make (.letter a) => .letter a
  | .make (.power c n) => .power (dec c) n
  | .make (.pair l r) => .pair (dec l) (dec r)

/-- The names an emitted item refers to. -/
def refs : Item → List ℕ
  | .keep i => [i]
  | .make (.letter _) => []
  | .make (.power c _) => [c]
  | .make (.pair l r) => [l,r]

/-- An emitted row is faithful for a duplicate-free vocabulary when its name decodes to the
symbol of its item, the width plane holds the spelling lengths of the names it refers to, and its
side bit is the parse flag of its symbol. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (L : List ParseSymbol) (w : ℕ → ℕ) (side : ℕ → Bool) (r : Row),
    L.Nodup → r.2 < L.length → vocDec L r.2=symOf (vocDec L) r.1 →
    (∀ x∈refs r.1,w x=(vocDec L x).spell.length) →
    (side r.2=true ↔ NativeParseInfo.flag op (vocDec L r.2)=1) →
    leafOK op (vocDec L) (vocName L) (entry w side r)
end DynApproxIdx.Main.NativeFaithfulRow


