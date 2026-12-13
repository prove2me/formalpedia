-- Prove2me | Definitions.hex_86.hex_b7.Def_DynApproxIdx_Main_NativeCharacterLifetimeDictionaryCount
-- name    : DynApproxIdx_Main_NativeCharacterLifetimeDictionaryCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T00:11:20.898911+00:00
-- url     : https://prove2.me/theorems/86b7e4e6-6bc0-5a54-8edd-a821efb9b26c
-- title:
--   Dictionary count under the character-edit lifetime bound
-- statement:
--   Over at most 4*s single-character edits, if each base-level paired update publishes at most two rows and tables stay valid, the table count grows by at most 8*s.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_bounded_lifetime_dictionary_count and the restricted operation-count bound.

import Definitions.hex_d7.hex_21.Def_DynApproxIdx_Main_NativeBoundedLifetimeDictionaryCount

namespace DynApproxIdx.Main.NativeCharacterLifetimeDictionaryCount
open OrderedNameTable NumericParsePass

/-- A sequence of at most `4*s` single-character edits, each publishing at most two base-level
rows, increases a valid dictionary by at most `8*s` names over its initial count. -/
def Spec : Prop :=
  ∀ (s n : ℕ) (t : ℕ → Table) (rows : ℕ → List Item),
    n ≤ 4*s →
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → t (i+1) = (pack (t i) (rows i)).2) →
    (∀ i, i < n → (rows i).length ≤ 2) →
    count (t n) ≤ count (t 0) + 8*s

end DynApproxIdx.Main.NativeCharacterLifetimeDictionaryCount


