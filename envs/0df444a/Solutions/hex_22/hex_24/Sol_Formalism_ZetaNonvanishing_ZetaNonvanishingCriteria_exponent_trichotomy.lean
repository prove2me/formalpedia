-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.exponent_trichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:24:10.657407+00:00
-- url     : https://prove2.me/submissions/42ad1dbb-2783-4204-a0d5-59af76cd5bc0

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
import Theorems.hex_1a.hex_7e.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_mul_succ_le_of_sq_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution (m r s b L k : ℕ) (hm : 2 ≤ m) (hb : b < s * m ^ 2)
    (hL : ∀ K, r * (m + 1) ≤ K * m → L ≤ K) (hL0 : r = 0 → L = 0) (hk : k ≤ m * r) :
    L ≤ s + k ∨ (1 ≤ r ∧ b ≤ m * r + (m + 1) * (m * r - k)) ∨
      L + b + 1 ≤ s + k + r + (m * r + (m + 1) * (m * r - k)) + 1 := by
  set D := m * r + (m + 1) * (m * r - k) with hD
  obtain ⟨j, hj⟩ : ∃ j, m * r = k + j := ⟨m * r - k, by omega⟩
  have hj' : m * r - k = j := by omega
  have h2 : m * (m * r) = m * (k + j) := by rw [hj]
  have key : (m + 1) ^ 2 * r = D + r + (m + 1) * k := by
    rw [hD, hj']
    nlinarith [hj, h2]
  by_cases hbig : r + D ≤ b
  · left
    exact hL _ (mul_succ_le_of_sq_mul_le m r s b k hm hb (by omega))
  · right; right
    set x := r + D - b with hx0
    have hx : x + b = r + D := by omega
    have hxm : x ≤ (m + 1) * x := by nlinarith [Nat.zero_le (m * x)]
    have he : (m + 1) ^ 2 * r ≤ (m + 1) * (k + x) + b := by nlinarith [hxm, key, hx]
    have := hL _ (mul_succ_le_of_sq_mul_le m r s b (k + x) hm hb he)
    omega
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
