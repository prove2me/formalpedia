-- Prove2me | solution 1 for AllRLorentzKKTHamming.plotkin_bit_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:45:28.799143+00:00
-- url     : https://prove2.me/submissions/1fedb69c-bd5d-48db-8f2f-17cca910d88e

import Mathlib
theorem solution (t a b : Int) (hab : a + b = 2 * t + 1) :
    4 * (a * b) ≤ 4 * (t * (t + 1)) := by
  have hb : b = 2*t+1-a := by omega
  subst hb
  rcases le_or_gt a t with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]
  · have h' : t + 1 ≤ a := h
    nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h')]
