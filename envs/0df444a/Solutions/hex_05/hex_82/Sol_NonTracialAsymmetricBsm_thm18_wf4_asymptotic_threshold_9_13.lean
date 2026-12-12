-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm18_wf4_asymptotic_threshold_9_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:22:47.986671+00:00
-- url     : https://prove2.me/submissions/6d6d8392-ba29-4975-8bb1-fb9c0f2d39c8

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (u D : Int) :
    (52 * (u * u) - 36 * (D * D) = 4 * (13 * (u * u) - 9 * (D * D))) ∧
    (0 < 52 * (u * u) - 36 * (D * D) ↔ 9 * (D * D) < 13 * (u * u)) := by
  constructor <;> omega
