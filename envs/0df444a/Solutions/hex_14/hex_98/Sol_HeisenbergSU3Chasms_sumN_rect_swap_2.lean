-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_rect_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:03:05.553656+00:00
-- url     : https://prove2.me/submissions/dafaf25e-3e61-45cb-afe1-2bced6d6d08d

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_30.hex_8d.Thm_HeisenbergSU3Chasms_sumN_add
import Theorems.hex_ff.hex_19.Thm_HeisenbergSU3Chasms_sumN_zero_of

open HeisenbergSU3Chasms

theorem solution (M N : Nat) (f : Nat → Nat → Rat) :
    sumN M (fun i => sumN N (fun j => f i j)) =
    sumN N (fun j => sumN M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumN]
    symm
    exact sumN_zero_of N _ (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumN]
    rw [sumN_add N (fun j => sumN k (fun i => f i j)) (fun j => f k j), ih]
