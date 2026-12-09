-- Prove2me | solution 1 for DistanceThreeEigSwitching.mul_ge_two_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:23:26.499227+00:00
-- url     : https://prove2.me/submissions/1feeae36-e877-4d6c-9c9b-9e4487d2bb08

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem solution (t p : Nat) (hp : p ≥ 2) (hsub : t - p ≥ 2) :
    p * (t - p) ≥ 2 * (t - 2) := by
  have hp' : p = (p - 2) + 2 := by omega
  have hs' : t - p = (t - p - 2) + 2 := by omega
  have ht2 : t - 2 = (p - 2) + (t - p - 2) + 2 := by omega
  calc p * (t - p)
      = ((p - 2) + 2) * ((t - p - 2) + 2) := by rw [← hp', ← hs']
    _ = (p - 2) * (t - p - 2) + 2 * (p - 2) + 2 * (t - p - 2) + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
    _ ≥ 2 * (p - 2) + 2 * (t - p - 2) + 4 := by omega
    _ = 2 * ((p - 2) + (t - p - 2) + 2) := by omega
    _ = 2 * (t - 2) := by rw [← ht2]
