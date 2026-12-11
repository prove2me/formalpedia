-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_laguerre3_lambda_min_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:40:11.989277+00:00
-- url     : https://prove2.me/submissions/44fc9779-ce18-4837-86cc-f13b58f5d165

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    (2 * (81 * (3 : Int) - 256) < 0) ∧ (∀ m : Int, 4 ≤ m → 0 < 2 * (81 * m - 256)) := by
  constructor
  · decide
  · intro m hm; omega
