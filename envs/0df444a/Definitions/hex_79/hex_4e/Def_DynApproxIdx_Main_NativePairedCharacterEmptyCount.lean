-- Prove2me | Definitions.hex_79.hex_4e.Def_DynApproxIdx_Main_NativePairedCharacterEmptyCount
-- name    : DynApproxIdx_Main_NativePairedCharacterEmptyCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T00:26:57.452431+00:00
-- url     : https://prove2.me/theorems/794e8f2b-2e88-50cc-9a9e-f06d0a16acd0
-- title:
--   Paired character lifetime count from empty table
-- statement:
--   If the base dictionary starts empty and a sequence of at most 4*s edits publishes old and new parse rows with at most two rows per edit, then the final dictionary has at most 8*s entries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Corollary of native_paired_character_lifetime_count and the empty table initialization used by the parse-level initializer.

import Definitions.hex_93.hex_65.Def_DynApproxIdx_Main_NativePairedCharacterLifetimeCount

namespace DynApproxIdx.Main.NativePairedCharacterEmptyCount
open OrderedNameTable NumericParsePass

/-- Starting from the initialized empty base dictionary removes the initial-count term from the
paired character-lifetime estimate. -/
def Spec : Prop :=
  ∀ (s n : ℕ) (t : ℕ → Table)
    (oldRows newRows : ℕ → List Item),
    n ≤ 4*s →
    t 0 = none →
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → valid (pack (t i) (oldRows i)).2) →
    (∀ i, i < n → t (i+1) = (pack (pack (t i) (oldRows i)).2 (newRows i)).2) →
    (∀ i, i < n → (oldRows i).length + (newRows i).length ≤ 2) →
    count (t n) ≤ 8*s

end DynApproxIdx.Main.NativePairedCharacterEmptyCount


