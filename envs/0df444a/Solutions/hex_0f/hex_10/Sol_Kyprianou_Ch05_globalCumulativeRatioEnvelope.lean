-- Prove2me | solution 1 for Kyprianou.Ch05.globalCumulativeRatioEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:26:11.614354+00:00
-- url     : https://prove2.me/submissions/d92c1d6c-d4c8-441a-b8ac-803476c93987

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
import Mathlib.Tactic.Positivity
open Filter Set Kyprianou.Ch05
set_option autoImplicit false

/-- Global doubling bounds the exponentially weighted cumulative ratio by an integrable polynomial envelope. -/
theorem solution (F : Real → Real) (p x y : Real) (hp : 0 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hfx : 0 < F x)
    (hm : Monotone F) (hn : ∀ z : Real, 0 ≤ F z)
    (hd : ∀ z : Real, 0 < z → F (2*z) ≤ (2:Real)^p*F z) :
    ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ Real.exp (-y)*(1+(2*y)^p) := by
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (Real.exp_nonneg _) (div_nonneg (hn _) hfx.le))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  by_cases h : 1 ≤ y
  · have hh := dyadicIncreasingPowerBound F x p x y hx hp le_rfl h
      (fun z _ => hn z) (hm.monotoneOn (Ici x)) (fun z hz => hd z (hx.trans_le hz))
    rw [mul_comm x y]
    exact ((div_le_iff₀ hfx).2 hh).trans (by linarith)
  · have hh : F (x*y) ≤ F x := hm (by nlinarith [le_of_not_ge h])
    exact ((div_le_iff₀ hfx).2 (show F (x*y) ≤ 1*F x by simpa using hh)).trans
      (by linarith [Real.rpow_nonneg (by positivity : (0:Real) ≤ 2*y) p])
