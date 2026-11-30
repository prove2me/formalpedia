-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_10_port_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:51:48.760701+00:00
-- url     : https://prove2.me/submissions/dfa647d9-49ae-4a84-926b-79199082deba

import Mathlib

theorem solution (r dq dA dtap dtva dtvp : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ dq)
    (hA : dA ≤ r + dq)
    (hcut : dtap = 0 ∨ dtap ≤ dA - 3 * r)
    (htri : dtvp ≤ dtva + dtap)
    (hcase : dtva = 0 ∨ (dtva ≤ r ∧ 6 * r < dq)) :
    dtap ≤ max 0 (dA - 3 * r) ∧ dtap ≤ max 0 (dq - 2 * r) ∧ dtvp ≤ dq := by
  have h1 : dtap ≤ max 0 (dA - 3 * r) := by
    rcases hcut with h | h
    · rw [h]; exact le_max_left _ _
    · exact h.trans (le_max_right _ _)
  have h2 : dtap ≤ max 0 (dq - 2 * r) :=
    h1.trans (max_le_max le_rfl (by linarith))
  refine ⟨h1, h2, ?_⟩
  rcases hcase with h | ⟨hv, h6⟩
  · rw [h, zero_add] at htri
    exact htri.trans (h2.trans (max_le hq (by linarith)))
  · have : dtva + dtap ≤ r + max 0 (dq - 2 * r) := add_le_add hv h2
    have hm : max 0 (dq - 2 * r) = dq - 2 * r := max_eq_right (by linarith)
    rw [hm] at this
    linarith
