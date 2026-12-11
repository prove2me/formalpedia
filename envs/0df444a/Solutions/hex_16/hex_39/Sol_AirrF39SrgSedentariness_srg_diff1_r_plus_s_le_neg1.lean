-- Prove2me | solution 1 for AirrF39SrgSedentariness.srg_diff1_r_plus_s_le_neg1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:32:59.928819+00:00
-- url     : https://prove2.me/submissions/e4631370-c605-48b8-84ed-7a59430bae68

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
import Theorems.hex_92.hex_de.Thm_AirrF39SrgSedentariness_srg_trace_difference_identity

open AirrF39SrgSedentariness

theorem solution (n k f g r s : Int)
    (hk2 : k ≥ 2) (hn4 : n ≥ 4) (hr0 : r ≥ 1) (hs0 : s ≤ -1) (hrk : r < k) (hrs_ub : r - s ≤ n - 1)
    (hsum : f + g = n - 1) (htr : f * r + g * s = -k)
    (hdiff : f - g = 1 ∨ f - g = -1) :
    r + s ≤ -1 := by
  have hid := srg_trace_difference_identity n k f g r s hsum htr
  by_cases h0 : r + s = 0
  · rw [h0, Int.mul_zero] at hid
    cases hdiff with
    | inl hp => rw [hp, Int.one_mul] at hid; omega
    | inr hm => rw [hm, Int.neg_mul, Int.one_mul] at hid; omega
  · by_cases hpos : r + s ≥ 1
    · have hn1_nonneg : (0 : Int) ≤ n - 1 := by omega
      have hprod : (n - 1) * 1 ≤ (n - 1) * (r + s) :=
        Int.mul_le_mul_of_nonneg_left hpos hn1_nonneg
      rw [Int.mul_one] at hprod
      cases hdiff with
      | inl hp => rw [hp, Int.one_mul] at hid; omega
      | inr hm => rw [hm, Int.neg_mul, Int.one_mul] at hid; omega
    · omega
