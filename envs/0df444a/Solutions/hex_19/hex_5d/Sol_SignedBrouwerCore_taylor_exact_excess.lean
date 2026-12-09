-- Prove2me | solution 1 for SignedBrouwerCore.taylor_exact_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:39:04.768477+00:00
-- url     : https://prove2.me/submissions/0aac4609-3116-4682-9fe1-215fd7883f13

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7
import Theorems.hex_96.hex_89.Thm_SignedBrouwerCore_signed_complete_excess_algebra
import Theorems.hex_e7.hex_07.Thm_SignedBrouwerCore_taylor_unitary_params

open SignedBrouwerCore

theorem solution (q : Nat) (hq : 1 ≤ q) :
    let r := q * q - q + 1
    let k := q * r
    let n := q * q * q + 1
    2 * (k * (n - 1 + q)) = n * (n - 1) + k * (k + 1) + q * (q - 1) * r := by
  have hqq : q ≤ q * q := Nat.le_mul_self q
  dsimp only
  have hr_pos : 1 ≤ q * q - q + 1 := by omega
  have hk_pos : 1 ≤ q * (q * q - q + 1) := Nat.mul_pos (by omega) hr_pos
  have hkr : q * (q * q - q + 1) + (q * q - q + 1) = q * q * q + 1 :=
    (taylor_unitary_params q).1
  have halg := signed_complete_excess_algebra (q * (q * q - q + 1)) (q * q - q + 1) hk_pos hr_pos
  rw [hkr] at halg
  -- halg: 2*k*(n-1) + 2*k + r*(r-1) = n*(n-1) + k*(k+1)
  -- Need: 2*k*q - 2*k - r*(r-1) = q*(q-1)*r
  -- Notice r - 1 = q*q - q = q*(q - 1)!
  have hr1 : q * q - q + 1 - 1 = q * (q - 1) := by
    have hq1 : q * (q - 1) + q = q * q := by
      have : q * (q - 1) + q * 1 = q * ((q - 1) + 1) := (Nat.mul_add q (q - 1) 1).symm
      rw [Nat.mul_one, Nat.sub_add_cancel hq] at this
      exact this
    omega
  have hdiff : 2 * (q * (q * q - q + 1) * q) =
      2 * (q * (q * q - q + 1)) + (q * q - q + 1) * (q * q - q + 1 - 1) +
        q * (q - 1) * (q * q - q + 1) := by
    rw [hr1]
    have c1 : (q * q - q + 1) * (q * (q - 1)) = q * (q - 1) * (q * q - q + 1) :=
      Nat.mul_comm _ _
    have c2 : q * (q * q - q + 1) * q = q * q * (q * q - q + 1) := by
      calc q * (q * q - q + 1) * q = (q * q - q + 1) * q * q := by rw [Nat.mul_comm q _]
        _ = (q * q - q + 1) * (q * q) := Nat.mul_assoc _ q q
        _ = q * q * (q * q - q + 1) := Nat.mul_comm _ _
    have c3 : q * (q - 1) + q = q * q := by
      have : q * (q - 1) + q * 1 = q * ((q - 1) + 1) := (Nat.mul_add q (q - 1) 1).symm
      rw [Nat.mul_one, Nat.sub_add_cancel hq] at this
      exact this
    have c4 : q * q * (q * q - q + 1) =
        q * (q - 1) * (q * q - q + 1) + q * (q * q - q + 1) := by
      rw [← Nat.add_mul, c3]
    rw [c1, c2, c4]
    omega
  have hexp : 2 * (q * (q * q - q + 1) * (q * q * q + 1 - 1 + q)) =
      2 * (q * (q * q - q + 1)) * (q * q * q + 1 - 1) +
        2 * (q * (q * q - q + 1) * q) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 (q * (q * q - q + 1))]
  omega
