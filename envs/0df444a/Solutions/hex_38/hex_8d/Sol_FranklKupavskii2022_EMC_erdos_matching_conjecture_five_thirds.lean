-- Prove2me | solution 1 for FranklKupavskii2022.EMC.erdos_matching_conjecture_five_thirds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:08.176665+00:00
-- url     : https://prove2.me/submissions/556d3fde-0c48-4a42-a644-f7e1aa7acfac

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Theorems.hex_79.hex_3d.Thm_FranklKupavskii2022_EMC_emc_one_point_six_six_six

open FranklKupavskii2022.EMC

theorem solution :
    ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ k → s₀ ≤ s →
      (5 / 3 : ℝ) * s * k - (2 / 3) * s ≤ n →
      emcMax n k s = n.choose k - (n - s).choose k := by
  obtain ⟨s₀, hs₀⟩ := emc_one_point_six_six_six (1 / 2000) (by norm_num)
  refine ⟨s₀, fun n k s hk hs hn => hs₀ s hs k hk n ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs' : (0 : ℝ) ≤ s := by positivity
  nlinarith
