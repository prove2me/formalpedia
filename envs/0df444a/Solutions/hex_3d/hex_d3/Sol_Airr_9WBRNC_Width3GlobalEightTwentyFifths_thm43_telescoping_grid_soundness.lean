-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm43_telescoping_grid_soundness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:49:52.492109+00:00
-- url     : https://prove2.me/submissions/85b1c28f-0d97-4765-93a3-f59aa9e3d479

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_c9.hex_c8.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_telescoping_aux

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution
    (F1 : Int → Int) (F2 : Int → Prop) (A_min S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int) (hg : ∀ k, g k ≤ g (k + 1)) (K : Nat)
    (htop : 0 < F1 (g K))
    (hba : A_min ≤ g 0 → F2 (S - g 0))
    (hbb : A_min ≤ g K → F2 (S - A_min))
    (hstep : ∀ k, k < K → A_min ≤ g (k + 1) → F1 (g k) ≤ 0 → F2 (S - g (k + 1)))
    (A : Int) (hmin : A_min ≤ A) :
    0 < F1 A ∨ F2 (S - A) := by
  if hF1 : 0 < F1 A then
    exact Or.inl hF1
  else
    have hF1le : F1 A ≤ 0 := by omega
    if hle : A ≤ g K then
      exact Or.inr (telescoping_aux F1 F2 A_min S hmono hconc g hg K A hmin hle hF1le hba hbb hstep)
    else
      have hgt : g K ≤ A := by omega
      have h := hmono (g K) A hgt
      omega
