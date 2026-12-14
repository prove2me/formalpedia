-- Prove2me | solution 1 for MindUpload.PeriodAudit.sharpConstantRadiusOfFiveSamplePeriodOverlap
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:00:02.122165+00:00
-- url     : https://prove2.me/submissions/c2e5524c-6655-45a5-b272-a530b3874ca1

import Mathlib.Data.Int.Basic


def near (e x y : ℤ) : Prop := x-e ≤ y ∧ y ≤ x+e
def periodTwo (e a b c d f : ℤ) : Prop :=
  ∃ x y, near e a x ∧ near e b y ∧ near e c x ∧ near e d y ∧ near e f x
def periodThree (e a b c d f : ℤ) : Prop :=
  ∃ x y z, near e a x ∧ near e b y ∧ near e c z ∧ near e d x ∧ near e f y
def constantFit (e a b c d f : ℤ) : Prop :=
  ∃ x, near e a x ∧ near e b x ∧ near e c x ∧ near e d x ∧ near e f x

theorem solution (e : ℤ) (he : 0 ≤ e) :
    (∀ a b c d f : ℤ, periodTwo e a b c d f → periodThree e a b c d f →
      constantFit (2*e) a b c d f) ∧
    (∀ r : ℤ, r < 2*e → ∃ a b c d f : ℤ,
      periodTwo e a b c d f ∧ periodThree e a b c d f ∧ ¬ constantFit r a b c d f) := by
  refine ⟨?_, ?_⟩
  · rintro a b c d f ⟨x, y, h1, h2, h3, h4, h5⟩ ⟨x', y', z, g1, g2, g3, g4, g5⟩
    simp only [near] at *
    refine ⟨(max (max (max (max a b) c) d) f + min (min (min (min a b) c) d) f) / 2, ?_⟩
    simp only [near]
    omega
  · intro r hr
    refine ⟨e, 3*e, -e, 3*e, e, ⟨0, 3*e, ?_⟩, ⟨2*e, 2*e, -e, ?_⟩, ?_⟩
    · simp only [near]; omega
    · simp only [near]; omega
    · rintro ⟨w, h1, h2, h3, h4, h5⟩
      simp only [near] at *
      omega

