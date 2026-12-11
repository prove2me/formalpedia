-- Prove2me | solution 2 for WeightedUnionClosed.global_monotone_half_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:44:25.094834+00:00
-- url     : https://prove2.me/submissions/762781d3-0805-4b14-81b7-b2d149a134af

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE
import Theorems.hex_74.hex_2e.Thm_WeightedUnionClosed_sumRange_add
import Theorems.hex_10.hex_f1.Thm_WeightedUnionClosed_sumRange_le

open WeightedUnionClosed

theorem solution (N : Nat) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i) :
    sumRange (fun i => wWithout i + wWith i) N ≤ 2 * sumRange wWith N := by
  rw [sumRange_add]
  have hle : sumRange wWithout N ≤ sumRange wWith N := sumRange_le wWithout wWith N hmon
  omega
