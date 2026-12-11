-- Prove2me | solution 2 for QuantumAllostery.T25_notch_100pct_contrast_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:19:18.009208+00:00
-- url     : https://prove2.me/submissions/56b78bc6-546e-4ef1-8416-9983fe519920

import Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int

open QuantumAllostery

theorem solution (R al s : Int)
    (hR : 0 < R) (hal : 0 < al) (hs : 0 < s) (hsq : al * (s * s) = R) :
    al * (s * s) + al * s + R = 2 * R + al * s ∧
    R * (al * s) < 2 * (al * (s * s)) + (1 + 2 * al + R * al) * s + (1 + 2 * R) := by
  have p1 : 0 < al * s := mul_pos_int hal hs
  refine ⟨by omega, ?_⟩
  simp only [Int.add_mul, Int.one_mul]
  have h1 : R * al * s = R * (al * s) := by ac_rfl
  have h2 : 2 * al * s = 2 * (al * s) := by ac_rfl
  rw [hsq, h1, h2]
  omega
