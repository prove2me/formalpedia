-- Prove2me | solution 1 for primeGaps168_six_factor_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:38:17.183255+00:00
-- url     : https://prove2.me/submissions/98f04286-8a18-4b34-9e81-217228e75249

import Mathlib

theorem solution (a b c d e f g : ℝ) (ha : a ≤ 0.45)
    (hl : 1-2*a ≤ b) (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d ≤ e)
    (h4 : e ≤ f) (h5 : f ≤ g) (hs : b+c+d+e+f+g = 1)
    (p : f+g < a ∨ 1-a < f+g)
    (q : b+g < a ∨ 1-a < b+g)
    (r : e+g < a ∨ 1-a < e+g)
    (t : b+c+f < a ∨ 1-a < b+c+f)
    (u : c+d+f < a ∨ 1-a < c+d+f)
    (v : c+e+f < a ∨ 1-a < c+e+f)
    (w : d+e+f < a ∨ 1-a < d+e+f) :
    (f+g < a ∧ d+e+f < a) ∨
    c+d+e+f < a ∨
    (1-2*a < f-e ∧ 1-2*a < g-f) ∨
    1-2*a < e-d := by
  have ht := t.resolve_right (by linarith)
  have hu := u.resolve_right (by linarith)
  rcases w with hw|hw
  · rcases p with hp|hp
    · exact Or.inl ⟨hp,hw⟩
    right
    rcases q with hq|hq
    · have hr := r.resolve_right (by linarith)
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (by linarith)
  · have hv := v.resolve_left (by linarith)
    exact Or.inr (Or.inr (Or.inr (by linarith)))
