-- Prove2me | solution 1 for ImprovedSteinerForest.Main.lemma_8_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:27:17.356168+00:00
-- url     : https://prove2.me/submissions/9d9e9d14-5b85-4f40-ac5a-f3f1ffc8764b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Theorems.hex_ac.hex_b6.Thm_ImprovedSteinerForest_Main_fixed_scalar_certificate
import Theorems.hex_33.hex_d5.Thm_ImprovedSteinerForest_Main_good_block_coefficients_nonneg
import Theorems.hex_9e.hex_3f.Thm_ImprovedSteinerForest_Main_bad_block_coefficients_nonneg

open ImprovedSteinerForest.Main.Certificate

theorem solution :
    wg + wr + nu = 1 ∧ 0 ≤ cE ∧ 0 ≤ cZ ∧ 0 ≤ cH ∧
      (∀ n j : ℕ, 2 ≤ n → 1 ≤ j → 2 * j ≤ n → 0 ≤ cG n j) ∧
      (∀ n : ℕ, 2 ≤ n → 0 ≤ cB n) ∧
      rhsCoeff ≤ rStar ∧ nu = 33801416789463 / 10 ^ 14 ∧ nu < 7 / 20 := by
  rcases ImprovedSteinerForest.Main.fixed_scalar_certificate with
    ⟨hcost, he, hz, hh, hrhs, hnu, hnu_bound⟩
  exact ⟨hcost, he, hz, hh,
    ImprovedSteinerForest.Main.good_block_coefficients_nonneg,
    ImprovedSteinerForest.Main.bad_block_coefficients_nonneg,
    hrhs, hnu, hnu_bound⟩
