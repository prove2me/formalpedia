-- Prove2me | solution 1 for ProperEqExtensive.Sec4.anchors_sorted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:04.155932+00:00
-- url     : https://prove2.me/submissions/2561f3e3-08c4-4840-9442-6371a5c349f3

import Mathlib

namespace ProperEqExtensive.Sec4

theorem anchors_sorted' (N : ℕ) (hN : 1 ≤ N) (εh xσ xσ' lσ lσ' : ℝ) (hεh : εh < 1 / (N : ℝ))
    (hx' : 0 < xσ') (h1 : lσ ≤ xσ) (h2 : xσ ≤ εh * xσ') (h3 : xσ' / N ≤ lσ') : lσ < lσ' := by
  have h4 : εh * xσ' < 1 / (N : ℝ) * xσ' := mul_lt_mul_of_pos_right hεh hx'
  have h5 : 1 / (N : ℝ) * xσ' = xσ' / N := by ring
  linarith

end ProperEqExtensive.Sec4

theorem solution (N : ℕ) (hN : 1 ≤ N) (εh xσ xσ' lσ lσ' : ℝ) (hεh : εh < 1 / (N : ℝ))
    (hx' : 0 < xσ') (h1 : lσ ≤ xσ) (h2 : xσ ≤ εh * xσ') (h3 : xσ' / N ≤ lσ') : lσ < lσ' :=
  ProperEqExtensive.Sec4.anchors_sorted' N hN εh xσ xσ' lσ lσ' hεh hx' h1 h2 h3
