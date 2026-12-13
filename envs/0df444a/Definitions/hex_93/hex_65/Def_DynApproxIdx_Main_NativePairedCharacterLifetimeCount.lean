-- Prove2me | Definitions.hex_93.hex_65.Def_DynApproxIdx_Main_NativePairedCharacterLifetimeCount
-- name    : DynApproxIdx_Main_NativePairedCharacterLifetimeCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T00:19:02.377835+00:00
-- url     : https://prove2.me/theorems/9365f4ad-6115-54a4-9a2c-a1ad1c320eb1
-- title:
--   Paired character lifetime dictionary count
-- statement:
--   If each of at most 4*s edits publishes old and new parse rows with combined length at most two, and each intermediate dictionary is valid, then the final dictionary count is at most its initial count plus 8*s.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived by composing the accepted paired lifetime dictionary count theorem with the 4*s restricted operation bound.

import Definitions.hex_b3.hex_de.Def_DynApproxIdx_Main_NativePairedLifetimeDictionaryCount

namespace DynApproxIdx.Main.NativePairedCharacterLifetimeCount
open OrderedNameTable NumericParsePass

/-- Combining the restricted operation count with the base-level row bound gives a linear
lifetime count for paired old/new publications. -/
def Spec : Prop :=
  ∀ (s n : ℕ) (t : ℕ → Table)
    (oldRows newRows : ℕ → List Item),
    n ≤ 4*s →
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → valid (pack (t i) (oldRows i)).2) →
    (∀ i, i < n → t (i+1) = (pack (pack (t i) (oldRows i)).2 (newRows i)).2) →
    (∀ i, i < n → (oldRows i).length + (newRows i).length ≤ 2) →
    count (t n) ≤ count (t 0) + 8*s

end DynApproxIdx.Main.NativePairedCharacterLifetimeCount


