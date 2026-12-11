-- Prove2me | solution 2 for RectangularKroneckerSharp.m4_zero_holes_from_2_and_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:01:18.212312+00:00
-- url     : https://prove2.me/submissions/8fa441fe-83c0-4beb-aa7d-63c9e1bdaffe

import Theorems.hex_24.hex_9c.Thm_RectangularKroneckerSharp_monoid_zero_holes_above_d

open RectangularKroneckerSharp

theorem solution (S : Nat → Prop)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (h2 : S 2) (h3 : S 3) :
    ∀ n, 2 ≤ n → S n := by
  refine monoid_zero_holes_above_d S 2 (by omega) hadd ?_
  intro r hr2 hr4
  by_cases h : r = 2
  · rw [h]; exact h2
  · have hr3 : r = 3 := by omega
    rw [hr3]; exact h3
