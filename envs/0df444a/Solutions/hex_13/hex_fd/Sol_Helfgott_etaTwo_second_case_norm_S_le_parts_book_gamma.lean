-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_norm_S_le_parts_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T01:20:20.869046+00:00
-- url     : https://prove2.me/submissions/1409f4c3-ea9e-4e50-946b-e06285289c67

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums
import Theorems.hex_6e.hex_9c.Thm_Helfgott_etaTwo_second_case_decomposition_book_gamma
import Theorems.hex_39.hex_25.Thm_Helfgott_etaTwo_second_case_S0inf_eq_zero_book_gamma
import Theorems.hex_bf.hex_5f.Thm_Helfgott_etaTwo_second_case_S0two_bound_book_gamma
open Real

open Helfgott

set_option maxHeartbeats 400000 in
theorem solution (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ)
    (hx : 1 ≤ x) (hV : (V : ℝ) ≤ x / 4) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      ‖typeILog α x (U : ℝ)‖ + ‖typeI2 α x (U : ℝ) (V : ℝ)‖ + ‖typeII α x U V‖ +
        3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hdec := etaTwo_second_case_decomposition_book_gamma α x U V hx0
  have hz := etaTwo_second_case_S0inf_eq_zero_book_gamma α x V hx0 hV
  have h2 := etaTwo_second_case_S0two_bound_book_gamma α x hx
  rw [hdec, hz, add_zero]
  calc ‖typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V + S0two α x‖
      ≤ ‖typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V‖ +
          ‖S0two α x‖ := norm_add_le _ _
    _ ≤ ‖typeILog α x (U : ℝ)‖ + ‖typeI2 α x (U : ℝ) (V : ℝ)‖ + ‖typeII α x U V‖ +
          ‖S0two α x‖ := by
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := by gcongr
