-- Prove2me | solution 1 for Helfgott.etaStar_mellin_decomp_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T22:16:26.428867+00:00
-- url     : https://prove2.me/submissions/0d1677fc-976b-45c8-b1a9-6b67c4a955bc

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_72.hex_5b.Thm_Helfgott_etaStar_mellin_expSum
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

/-- The Mellin decomposition of the eta-star exponential sum into an average of eta-two
sums, obtained from the platform lemma `etaStar_mellin_expSum` by the triangle inequality. -/
theorem etaStar_mellin_decomp_aux (x : ℝ) (hx : 0 < x) (α : AddCircle (1 : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖
      ≤ ∫ w in Set.Ioi (0 : ℝ), ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ * (phi w / w) := by
  have h := (etaStar_mellin_expSum x hx α).2.2
  have hL : coordinatedExpSum etaStar x α =
      expSum (fun n : ℕ =>
        ((ArithmeticFunction.vonMangoldt n * etaStar ((n : ℝ) / x) : ℝ) : ℂ)) α := rfl
  rw [hL]
  refine h.trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  simp only [coordinatedExpSum]
  have harg : ∀ n : ℕ, (n : ℝ) / (x * w / 49) = (n : ℝ) / (w * (x / 49)) := fun n => by
    rw [show x * w / 49 = w * (x / 49) by ring]
  simp_rw [harg]

end Helfgott

open Helfgott in
/-- **Mellin decomposition of the eta-star exponential sum.** -/
theorem solution (x : ℝ) (hx : 0 < x) (α : AddCircle (1 : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖
      ≤ ∫ w in Set.Ioi (0 : ℝ), ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ * (phi w / w) :=
  etaStar_mellin_decomp_aux x hx α
