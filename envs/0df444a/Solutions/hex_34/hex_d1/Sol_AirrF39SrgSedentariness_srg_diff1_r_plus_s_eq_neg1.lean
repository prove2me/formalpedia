-- Prove2me | solution 1 for AirrF39SrgSedentariness.srg_diff1_r_plus_s_eq_neg1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:33:16.312672+00:00
-- url     : https://prove2.me/submissions/2192c8b2-4a6f-428e-9001-6affb018146b

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
import Theorems.hex_16.hex_39.Thm_AirrF39SrgSedentariness_srg_diff1_r_plus_s_le_neg1

open AirrF39SrgSedentariness

theorem solution (n k f g r s : Int)
    (hk2 : k ≥ 2) (hkbar2 : n - 1 - k ≥ 2)
    (hr1 : r ≥ 1) (hs2 : s ≤ -2) (hrk : r < k) (hs_bar : -1 - s < n - 1 - k)
    (hsum : f + g = n - 1) (htr : f * r + g * s = -k)
    (hdiff : f - g = 1 ∨ f - g = -1) :
    r + s = -1 := by
  have hn4 : n ≥ 4 := by omega
  have hle : r + s ≤ -1 :=
    srg_diff1_r_plus_s_le_neg1 n k f g r s hk2 hn4 hr1 (by omega) hrk (by omega) hsum htr hdiff
  have htr_comp : g * (-1 - s) + f * (-1 - r) = -(n - 1 - k) := by
    simp only [Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega
  have hdiff_comp : g - f = 1 ∨ g - f = -1 := by
    cases hdiff with
    | inl hp => exact Or.inr (by omega)
    | inr hm => exact Or.inl (by omega)
  have hle_comp : (-1 - s) + (-1 - r) ≤ -1 :=
    srg_diff1_r_plus_s_le_neg1 n (n - 1 - k) g f (-1 - s) (-1 - r)
      hkbar2 hn4 (by omega) (by omega) hs_bar (by omega) (by omega) htr_comp hdiff_comp
  omega
