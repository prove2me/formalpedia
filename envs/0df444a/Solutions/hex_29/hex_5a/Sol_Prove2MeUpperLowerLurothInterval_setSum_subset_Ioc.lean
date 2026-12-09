-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.setSum_subset_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:08:15.97439+00:00
-- url     : https://prove2.me/submissions/decd5abe-c27d-4d8d-a67e-260c4d669ee7

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_ca.hex_a4.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_subset_Icc
import Theorems.hex_d9.hex_ee.Thm_Prove2MeUpperLowerLurothInterval_lowerDigitSet_subset_Ioc

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    setSum (upperDigitSet k) (lowerDigitSet k) ⊆ Set.Ioc (diameter k) (1 + diameter k) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  have h1 := upperDigitSet_subset_Icc k hk hx
  have h2 := lowerDigitSet_subset_Ioc k hk hy
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
