-- Prove2me | Definitions.hex_42.hex_aa.Def_SscCoverTimeClaim
-- name    : SscCoverTimeClaim
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:37:32.461035+00:00
-- url     : https://prove2.me/theorems/42aae2d3-fa8e-5967-bbe0-e2665099bb42
-- title:
--   Total cost of guessing and contraction
-- statement:
--   The number of guessed tuples multiplied by the worst per-tuple charge fits the promised exponential budget.

import Definitions.hex_31.hex_f4.Def_SscCoverCharge
import Definitions.hex_ca.hex_c5.Def_SscCoverLocalCost

namespace Ssc.CoverTimeClaim

open CoverGrowth CoverParameters CoverLocalCost

theorem charges {n m k : ℕ} (sets : Fin m→Finset (Fin n)) (c : ℕ) (hk : 0<k) (huge : 4096≤H n)
    (range : epsilon k n≤1/3) (bounds : CoverWindow.Bounds n m k)
    (local_ : ∀C∈CoverOptimum.parts sets k,∀j<2^CoverGuess.width n (groups n),
      cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
        (CoverMinimum.cursor n (groups n) j)).s≤5*(mass k n*logFactor k n)) :
    ((2^CoverGuess.width n (groups n)*CoverCharge.peak sets c k:ℕ):ℝ)≤factor k n^((5*(c:ℝ)+2)*mass k n) := by
  obtain ⟨_,X1,F2,L1⟩ := factors hk huge range bounds
  let X := mass k n
  let f := logFactor k n
  let u : ℝ := c*(5*(X*f))
  let W := CoverGuess.width n (groups n)
  have X0 : 0≤X := by change 1≤X at X1; linarith
  have f0 : 0≤f := by change 1≤f at L1; linarith
  have u0 : 0≤u := by dsimp only [u];positivity
  have one : 1≤X*f := (by simpa only [one_mul] using mul_le_mul X1 L1 (by norm_num : (0:ℝ)≤1) X0)
  have lower : X≤X*f := by simpa using mul_le_mul_of_nonneg_left L1 X0
  have peak := CoverCharge.uniform sets c k u (fun C hC j hj=>mul_le_mul_of_nonneg_left (local_ C hC j hj) (Nat.cast_nonneg _))
  have both : 2^W*CoverCharge.peak sets c k≤2^(W+⌈u⌉₊) := by rw [pow_add]; exact Nat.mul_le_mul_left _ peak
  have big : (W:ℝ)+(⌈u⌉₊:ℝ)≤f*((5*(c:ℝ)+2)*X) := by
    have h := Nat.ceil_lt_add_one u0
    have w : (W:ℝ)≤X := bounds.guesses
    dsimp only [u] at h
    nlinarith
  calc
    _ ≤ ((2^(W+⌈u⌉₊):ℕ):ℝ) := by exact_mod_cast both
    _ = (2:ℝ)^((W:ℝ)+(⌈u⌉₊:ℝ)) := by push_cast; rw [←Nat.cast_add,Real.rpow_natCast]
    _ ≤ (2:ℝ)^(f*((5*(c:ℝ)+2)*X)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) big
    _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),show (2:ℝ)^f=factor k n from
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

end Ssc.CoverTimeClaim


