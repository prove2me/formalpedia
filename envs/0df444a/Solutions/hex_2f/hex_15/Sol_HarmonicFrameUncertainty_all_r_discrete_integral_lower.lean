-- Prove2me | solution 1 for HarmonicFrameUncertainty.all_r_discrete_integral_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:42:12.273078+00:00
-- url     : https://prove2.me/submissions/932ede08-322c-4300-aaec-3063942ad81c

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_2e.hex_d5.Thm_HarmonicFrameUncertainty_geomSum_pair_bound
import Theorems.hex_4f.hex_7c.Thm_HarmonicFrameUncertainty_geomSum_telescoping

open HarmonicFrameUncertainty

theorem solution (r : Nat) (hr : 1 ≤ r) :
    ∀ M : Nat,
      2 * M ^ (2 * r + 1) + (2 * r + 1) * M ^ (2 * r) ≤ 2 * (2 * r + 1) * powSum r M
  | 0 => by
    have h1 : 0 ^ (2 * r + 1) = 0 := Nat.zero_pow (by omega)
    have h2 : 0 ^ (2 * r) = 0 := Nat.zero_pow (by omega)
    simp [powSum, h1, h2]
  | M + 1 => by
    have ih := solution r hr M
    change 2 * (M + 1) ^ (2 * r + 1) + (2 * r + 1) * (M + 1) ^ (2 * r) ≤
      2 * (2 * r + 1) * (powSum r M + (M + 1) ^ (2 * r))
    rw [Nat.mul_add (2 * (2 * r + 1))]
    have htele := geomSum_telescoping (M + 1) M (by omega) (2 * r)
    have hdiff : (M + 1) - M = 1 := by omega
    rw [hdiff, Nat.one_mul] at htele
    have hpair := geomSum_pair_bound (M + 1) M (by omega) (2 * r)
    rw [Nat.mul_add (2 * r + 1)] at hpair
    have hstep : 2 * (M + 1) ^ (2 * r + 1) ≤
        2 * M ^ (2 * r + 1) + (2 * r + 1) * (M + 1) ^ (2 * r) + (2 * r + 1) * M ^ (2 * r) := by
      rw [← htele, Nat.mul_add 2]
      omega
    have h2 : 2 * (2 * r + 1) * (M + 1) ^ (2 * r) =
        (2 * r + 1) * (M + 1) ^ (2 * r) + (2 * r + 1) * (M + 1) ^ (2 * r) := by
      rw [Nat.mul_assoc, show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    omega
