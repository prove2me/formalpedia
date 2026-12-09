-- Prove2me | solution 1 for CartanSymmetricSpaceSync.circulant_n8_s2_stability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:42:10.392994+00:00
-- url     : https://prove2.me/submissions/b7fafbc0-cc65-4756-bcf7-5f37b61ae426

theorem solution (w1 : Int) (hw1 : 0 < w1)
    (lam : Int) (hlam : 0 < lam) :
    0 < w1 * lam + 0 ∧ 0 < 1 + 2 * w1 ∧ (2 * 2 + 1 = (5 : Int)) := by
  exact ⟨by have := Int.mul_pos hw1 hlam; omega, by omega, by decide⟩
