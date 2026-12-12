-- Prove2me | solution 1 for MindUpload.RankRepair.exactTwoFirstFinishersRepair
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:01:14.859806+00:00
-- url     : https://prove2.me/submissions/77ed29b4-9c19-44dc-812c-e10a70b0e70d

import Mathlib.Tactic.Ring

theorem solution
    (a b c d h K : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    let C : ℤ → ℤ := fun r => max r (-r)
    (∃ w x y z : ℤ, w+h ≤ y ∧ w+h ≤ z ∧ x+h ≤ y ∧ x+h ≤ z ∧
      C (w-a)+C (x-b)+C (y-c)+C (z-d) ≤ K) ↔
    max 0 (max (b+h-c) (a+b+2*h-c-d)) ≤ K := by
  intro C
  constructor
  · rintro ⟨w, x, y, z, h1, h2, h3, h4, hK⟩
    simp only [C] at hK
    omega
  · intro hK
    refine ⟨min a (min (max a (c-h)) (min b (d-h))), min b (min (max a (c-h)) (min b (d-h))),
      max c (min (max a (c-h)) (min b (d-h)) + h), max d (min (max a (c-h)) (min b (d-h)) + h), ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [C]) <;> omega


