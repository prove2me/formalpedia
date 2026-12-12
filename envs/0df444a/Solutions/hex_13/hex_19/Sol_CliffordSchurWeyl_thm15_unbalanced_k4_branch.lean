-- Prove2me | solution 1 for CliffordSchurWeyl.thm15_unbalanced_k4_branch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:31:05.080032+00:00
-- url     : https://prove2.me/submissions/be4d65eb-8a6e-4dfc-b403-07733db03eae

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (p q : Int) (h2p : q ≤ 2 * p) (hq : 0 ≤ q) :
    3 * (q * q) ≤ 8 * (p * p) + 4 * ((q - p) * (q - p)) := by
  have h1 := mul_sub_sq q p
  have h2 : 8 * (p * p) + 4 * ((q - p) * (q - p)) - 3 * (q * q) =
            (2 * p - q) * (6 * p - q) := by
    rw [h1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : (2 * p) * (6 * p) = 12 * (p * p) := by rw [mul_cp]; rfl
    have c2 : (2 * p) * q = 2 * (q * p) := by ac_rfl
    have c3 : q * (6 * p) = 6 * (q * p) := by ac_rfl
    rw [c1, c2, c3]; omega
  have hpos : 0 ≤ (2 * p - q) * (6 * p - q) := Int.mul_nonneg (by omega) (by omega)
  omega
