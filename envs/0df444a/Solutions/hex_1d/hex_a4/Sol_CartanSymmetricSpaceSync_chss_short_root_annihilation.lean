-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_short_root_annihilation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:38:08.181337+00:00
-- url     : https://prove2.me/submissions/09d87cdf-8861-41c2-91f9-8c00899e3d0d

theorem solution (p1 m1 p2 m2 : Int)
    (h : (m1 = 0 ∧ m2 = 0) ∨ (p1 = 0 ∧ p2 = 0)) :
    2 * (p1 * m2 + m1 * p2) = 0 := by
  rcases h with ⟨hm1, hm2⟩ | ⟨hp1, hp2⟩
  · subst hm1; subst hm2; simp
  · subst hp1; subst hp2; simp
