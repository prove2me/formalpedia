-- Prove2me | solution 1 for SFTvsICL.proposition_g_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:12:30.197947+00:00
-- url     : https://prove2.me/submissions/49b70e89-5ff9-465d-a72f-96bb3c91aa27

import Mathlib

open Set

theorem solution (A B : ℝ) (hB : 0 < B) :
    StrictAntiOn (fun x : ℝ => Real.sqrt ((x - A) ^ 2 + B) - (x - A)) (Ioi A) := by
  intro x hx y hy hxy
  have hx' : 0 < x - A := sub_pos.mpr hx
  have hy' : 0 < y - A := sub_pos.mpr hy
  have hs (t : ℝ) (ht : 0 < t) : Real.sqrt (t^2+B) - t = B / (Real.sqrt (t^2+B)+t) := by
    apply (eq_div_iff (by positivity : Real.sqrt (t^2+B)+t ≠ 0)).mpr
    nlinarith [Real.sq_sqrt (show 0 ≤ t^2+B by positivity)]
  dsimp only
  rw [hs _ hx',hs _ hy']
  exact div_lt_div_of_pos_left hB (by positivity) (add_lt_add_of_le_of_lt
    (Real.sqrt_le_sqrt (by nlinarith)) (by linarith))
