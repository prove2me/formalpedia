-- Prove2me | solution 1 for Hlawka330.b2s0budget
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:26:55.958122+00:00
-- url     : https://prove2.me/submissions/0e0a5f57-49fe-412e-841b-0658f34bf29e

import Theorems.hex_24.hex_7a.Thm_Hlawka330_b2s0budgetc0
import Theorems.hex_1e.hex_bd.Thm_Hlawka330_b2s0budgetc1
import Theorems.hex_c7.hex_08.Thm_Hlawka330_b2s0budgetc2
import Theorems.hex_58.hex_04.Thm_Hlawka330_b2s0budgetc3
import Theorems.hex_bd.hex_dc.Thm_Hlawka330_b2s0budgetc4
import Theorems.hex_13.hex_0e.Thm_Hlawka330_b2s0budgetc5
import Theorems.hex_6f.hex_51.Thm_Hlawka330_b2s0budgetc6
import Theorems.hex_d6.hex_04.Thm_Hlawka330_b2s0budgetc7
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((17/5:ℚ):ℝ)≤p → p≤((69/20:ℚ):ℝ) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-29/50:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-21/40:ℚ):ℝ)) →
    ((13/2000:ℚ):ℝ)≤tripleDeficit p (cyclicConstant p) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  intro hp0 hp1 hm hd
  by_cases hx0 : p≤((109/32:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc0 p Y hp0 hx0 hm hd
  by_cases hx1 : p≤((273/80:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc1 p Y (le_of_not_ge hx0) hx1 hm hd
  by_cases hx2 : p≤((547/160:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc2 p Y (le_of_not_ge hx1) hx2 hm hd
  by_cases hx3 : p≤((137/40:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc3 p Y (le_of_not_ge hx2) hx3 hm hd
  by_cases hx4 : p≤((549/160:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc4 p Y (le_of_not_ge hx3) hx4 hm hd
  by_cases hx5 : p≤((55/16:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc5 p Y (le_of_not_ge hx4) hx5 hm hd
  by_cases hx6 : p≤((551/160:ℚ):ℝ)
  · exact Hlawka330.b2s0budgetc6 p Y (le_of_not_ge hx5) hx6 hm hd
  exact Hlawka330.b2s0budgetc7 p Y (le_of_not_ge hx6) hp1 hm hd

#print axioms solution
