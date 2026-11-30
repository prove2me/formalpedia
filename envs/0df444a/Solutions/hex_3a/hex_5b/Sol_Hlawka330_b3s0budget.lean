-- Prove2me | solution 1 for Hlawka330.b3s0budget
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:24:32.280244+00:00
-- url     : https://prove2.me/submissions/ebf74604-a505-4d29-a315-09967a75c978

import Theorems.hex_89.hex_87.Thm_Hlawka330_b3s0budgetc0
import Theorems.hex_24.hex_6d.Thm_Hlawka330_b3s0budgetc1
import Theorems.hex_20.hex_44.Thm_Hlawka330_b3s0budgetc2
import Theorems.hex_34.hex_fe.Thm_Hlawka330_b3s0budgetc3
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((69/20:ℚ):ℝ)≤p → p≤((7/2:ℚ):ℝ) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-29/50:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-21/40:ℚ):ℝ)) →
    ((11/2000:ℚ):ℝ)≤tripleDeficit p (cyclicConstant p) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  intro hp0 hp1 hm hd
  by_cases hx0 : p≤((277/80:ℚ):ℝ)
  · exact Hlawka330.b3s0budgetc0 p Y hp0 hx0 hm hd
  by_cases hx1 : p≤((139/40:ℚ):ℝ)
  · exact Hlawka330.b3s0budgetc1 p Y (le_of_not_ge hx0) hx1 hm hd
  by_cases hx2 : p≤((279/80:ℚ):ℝ)
  · exact Hlawka330.b3s0budgetc2 p Y (le_of_not_ge hx1) hx2 hm hd
  exact Hlawka330.b3s0budgetc3 p Y (le_of_not_ge hx2) hp1 hm hd

#print axioms solution
