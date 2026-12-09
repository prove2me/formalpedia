-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_bridge_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T04:27:01.713237+00:00
-- url     : https://prove2.me/submissions/2ab53dbf-af1f-4e88-ab53-b2d167a19a52
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_3d.hex_49.Thm_Helfgott_etaTwo_second_case_bridge_core_book
import Theorems.hex_86.hex_16.Thm_Helfgott_etaTwo_second_case_bridge_ratio_book

open Real

open Helfgott

set_option maxHeartbeats 1000000 in
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hlow : 2 * (z ^ (1 / 3 : ℝ) / 6) *
        (1 - (z ^ (1 / 3 : ℝ) / 6) / (3 / 4 * z ^ (2 / 3 : ℝ))) ≤ |δ| * (q : ℝ) / 4) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      1.434 * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) *
        (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) := by
  exact etaTwo_second_case_bridge_core_book z δ a q α hz happrox hq1 hcop hqQ hδ hqT
    (etaTwo_second_case_bridge_ratio_book z q hz hq1 hqT) hlow
