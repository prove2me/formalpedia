-- Prove2me | solution 1 for Noba2021.Bridges.barrierJumpCashExactCancellation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:23:28.881066+00:00
-- url     : https://prove2.me/submissions/a66edb1a-88a2-4455-b4c8-002811871bd1

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (a b β y l r : ℝ)
    (hab : a≤b) (hl : 0≤l) (hr : 0≤r) (hSep : l=0 ∨ r=0)
    (hL : 0<l → y=b) (hR : 0<r → y=0)
    (hUpper : ∀ z≥a, w z=w a+(z-a))
    (hLower : ∀ z≤0, w z=w 0+β*z) :
    w y-w (y+l-r)+l-β*r=0 := by
  rcases hSep with hl₀|hr₀
  · rw [hl₀,add_zero,add_zero]
    by_cases h : r=0
    · simp [h]
    · have hp : 0<r := lt_of_le_of_ne hr (Ne.symm h)
      rw [hR hp,hLower (0-r) (by linarith)]
      ring
  · rw [hr₀,sub_zero,mul_zero,sub_zero]
    by_cases h : l=0
    · simp [h]
    · have hp : 0<l := lt_of_le_of_ne hl (Ne.symm h)
      rw [hL hp,hUpper b hab,hUpper (b+l) (by linarith)]
      ring
