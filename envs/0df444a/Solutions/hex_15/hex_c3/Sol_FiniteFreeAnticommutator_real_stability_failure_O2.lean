-- Prove2me | solution 1 for FiniteFreeAnticommutator.real_stability_failure_O2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:39:25.895483+00:00
-- url     : https://prove2.me/submissions/7c505879-4b62-4ec5-b2b3-b4d265a92b57

theorem solution :
    let im_w1 : Int := 29
    let im_w2 : Int := 5
    let im_x  : Int := 2
    im_w1 > 0 ∧ im_w2 > 0 ∧ im_x > 0 ∧
    8 * (-(im_x * im_x)) + 8 * (-(im_w1 + im_w2) * im_x) - (-(im_w1 - im_w2) * (im_w1 - im_w2)) = 0 := by
  decide
