-- Prove2me | Definitions.hex_f6.hex_66.Def_V2T29_EtaTwoBridge
-- name    : V2T29_EtaTwoBridge
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T01:30:47.167026+00:00
-- url     : https://prove2.me/theorems/f6660028-6812-51c6-a199-4ae9b0824e52
-- title:
--   V2T29_EtaTwoBridge
-- statement:
--   Bridge: etaTwo = eta2, coordinatedExpSum = S (at a real point)

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_af.hex_80.Def_V2T3_Decomposition

set_option maxRecDepth 4000000

namespace Helfgott

/-- The book's `η₂` and the development's `eta2` are the same function. -/
theorem etaTwo_eq_eta2 : etaTwo = TernaryGoldbach.Helfgott.eta2 := rfl

/-- `fourier n` at a real point, in terms of the development's `e`. -/
theorem fourier_eq_e (n : ℤ) (t : ℝ) :
    fourier n ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.e (n * t) := by
  rw [fourier_coe_apply]
  simp only [TernaryGoldbach.e]
  congr 1
  push_cast
  ring

/-- `coordinatedExpSum` is the development's `S`. -/
theorem coordinatedExpSum_eq_S (η : ℝ → ℝ) (x t : ℝ) :
    coordinatedExpSum η x ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.Helfgott.S η x t := by
  unfold coordinatedExpSum expSum TernaryGoldbach.Helfgott.S
  refine tsum_congr fun n => ?_
  rw [fourier_eq_e]
  push_cast
  ring

end Helfgott


