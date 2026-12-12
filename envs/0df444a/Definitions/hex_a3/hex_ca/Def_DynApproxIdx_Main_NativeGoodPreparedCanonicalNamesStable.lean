-- Prove2me | Definitions.hex_a3.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalNamesStable
-- name    : DynApproxIdx_Main_NativeGoodPreparedCanonicalNamesStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T10:39:09.658558+00:00
-- url     : https://prove2.me/theorems/a3ca31c1-3354-5425-823b-b5c6d612d331
-- title:
--   Stability of existing canonical letter names
-- statement:
--   A prepared letter edit extends its old duplicate-free vocabulary by appending names. Consequently, every symbol already in the old vocabulary has the same canonical list index after ingress.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, expressing the stable identifier invariant needed by incremental parse edits.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodPreparedCanonicalNamesStable
open NativeLetterIngress NativeStartEditDirectory OrderedNameTable

/-- Letter ingress extends its vocabulary by appending names. Therefore canonical indices of
all symbols already present in the old vocabulary are unchanged by a prepared edit. -/
def Spec : Prop :=
  ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T s u d words L' →
    ∀ x ∈ L, L'.idxOf x = L.idxOf x

end DynApproxIdx.Main.NativeGoodPreparedCanonicalNamesStable


