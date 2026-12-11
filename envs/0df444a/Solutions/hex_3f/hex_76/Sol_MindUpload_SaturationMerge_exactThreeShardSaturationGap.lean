-- Prove2me | solution 1 for MindUpload.SaturationMerge.exactThreeShardSaturationGap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:46:35.222811+00:00
-- url     : https://prove2.me/submissions/1059ce83-955c-4137-b51a-0fbf8a0dea18

import Mathlib

theorem solution
    (M x y z : ℤ)
    (hx : 0 ≤ x) (hxM : x ≤ M) (hy : 0 ≤ y) (hyM : y ≤ M)
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    let C : ℤ → ℤ := fun w => max (-M) (min M w)
    C (y + C (x-z)) = C (x + C (y-z)) ∧
    C (x + C (y-z)) - C (C (x+y)-z) = min z (max 0 (x+y-M)) := by
  intro C
  simp only [C]
  constructor <;> omega
