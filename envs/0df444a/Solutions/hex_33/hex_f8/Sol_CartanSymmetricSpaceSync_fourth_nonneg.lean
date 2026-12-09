-- Prove2me | solution 1 for CartanSymmetricSpaceSync.fourth_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:36:12.78382+00:00
-- url     : https://prove2.me/submissions/0b36cf8f-ae45-4aab-bce0-6d4e7fba7c18

import Theorems.hex_96.hex_ab.Thm_CartanSymmetricSpaceSync_sq_nonneg

open CartanSymmetricSpaceSync

theorem solution (x : Int) : 0 ≤ (x * x) * (x * x) :=
  sq_nonneg (x * x)
