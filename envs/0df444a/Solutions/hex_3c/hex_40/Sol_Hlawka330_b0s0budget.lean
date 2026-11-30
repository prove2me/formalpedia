-- Prove2me | solution 1 for Hlawka330.b0s0budget
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:28:30.654808+00:00
-- url     : https://prove2.me/submissions/ed17efdb-463b-450e-af95-33b1552e7e1a

import Theorems.hex_ef.hex_f4.Thm_Hlawka330_b0s0budgetc0
import Theorems.hex_56.hex_2a.Thm_Hlawka330_b0s0budgetc1
import Theorems.hex_ec.hex_c5.Thm_Hlawka330_b0s0budgetc2
import Theorems.hex_66.hex_84.Thm_Hlawka330_b0s0budgetc3
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((33/10:ℚ):ℝ)≤p → p≤((67/20:ℚ):ℝ) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-29/50:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-21/40:ℚ):ℝ)) →
    ((1/125:ℚ):ℝ)≤tripleDeficit p (cyclicConstant p) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  intro hp0 hp1 hm hd
  by_cases hx0 : p≤((53/16:ℚ):ℝ)
  · exact Hlawka330.b0s0budgetc0 p Y hp0 hx0 hm hd
  by_cases hx1 : p≤((133/40:ℚ):ℝ)
  · exact Hlawka330.b0s0budgetc1 p Y (le_of_not_ge hx0) hx1 hm hd
  by_cases hx2 : p≤((267/80:ℚ):ℝ)
  · exact Hlawka330.b0s0budgetc2 p Y (le_of_not_ge hx1) hx2 hm hd
  exact Hlawka330.b0s0budgetc3 p Y (le_of_not_ge hx2) hp1 hm hd

#print axioms solution
