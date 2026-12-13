-- Prove2me | Definitions.hex_4a.hex_aa.Def_DynApproxIdx_Main_NativeRestrictedLifetimeDictionaryCount
-- name    : DynApproxIdx_Main_NativeRestrictedLifetimeDictionaryCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T00:02:30.238736+00:00
-- url     : https://prove2.me/theorems/4aaab7a6-d458-54ed-bfc2-c17e08938760
-- title:
--   Dictionary count under the restricted lifetime bounds
-- statement:
--   Over at most 4*s edits, if each level-zero paired publication packs at most six total rows and each table remains valid, the table count grows by at most 24*s.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the bounded lifetime dictionary count and the operation-count bound in RestrictedSeq.

import Definitions.hex_d7.hex_21.Def_DynApproxIdx_Main_NativeBoundedLifetimeDictionaryCount

namespace DynApproxIdx.Main.NativeRestrictedLifetimeDictionaryCount
open OrderedNameTable NumericParsePass

/-- Restricted operation streams have at most `4*s` operations. If a paired character edit
publishes at most six total rows at level zero, the lifetime count grows by at most `24*s`. -/
def Spec : Prop :=
  ∀ (s n : ℕ) (t : ℕ → Table) (rows : ℕ → List Item),
    n ≤ 4*s →
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → t (i+1) = (pack (t i) (rows i)).2) →
    (∀ i, i < n → (rows i).length ≤ 6) →
    count (t n) ≤ count (t 0) + 24*s

end DynApproxIdx.Main.NativeRestrictedLifetimeDictionaryCount


