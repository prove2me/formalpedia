-- Prove2me | Definitions.hex_ac.hex_0a.Def_SscSubsetCode
-- name    : SscSubsetCode
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:24.595418+00:00
-- url     : https://prove2.me/theorems/ac0a18b3-8978-5f95-afcc-05e3f459e944
-- title:
--   Rank and unrank for fixed-cardinality blocks
-- statement:
--   The executable colexicographic encoder and decoder split at the last input element, using the appropriate binomial coefficient. They apply to the compressed choices in both CSP reductions.

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Nat.Choose.Basic

namespace Ssc

/-- Decode in colex order, splitting the rank interval into subsets which exclude the
last element and subsets which include it. Out-of-range words are rejected. -/
def unrank : ℕ → ℕ → ℕ → Option (Finset ℕ)
  | 0, k, j => if k = 0 ∧ j = 0 then some ∅ else none
  | _+1, 0, j => if j = 0 then some ∅ else none
  | n+1, k+1, j =>
    if j < n.choose (k+1) then unrank n (k+1) j
    else (unrank n k (j - n.choose (k+1))).map (insert n)

def subsetRank : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, k+1, S =>
    if n ∈ S then n.choose (k+1) + subsetRank n k (S.erase n)
    else subsetRank n (k+1) S

end Ssc


