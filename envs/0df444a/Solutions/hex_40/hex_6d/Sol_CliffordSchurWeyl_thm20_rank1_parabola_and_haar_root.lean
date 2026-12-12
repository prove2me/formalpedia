-- Prove2me | solution 1 for CliffordSchurWeyl.thm20_rank1_parabola_and_haar_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:32:23.266165+00:00
-- url     : https://prove2.me/submissions/14419f19-79b4-45fc-81ad-05e6840172c5

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (t q : Int) :
    (25 * (2 * (t * t)) - 80 * (t * q) + 25 * (q * q) =
     2 * ((5 * t - 4 * q) * (5 * t - 4 * q)) - 7 * (q * q)) ∧
    (16 * 16 - 4 * 10 * 5 = 56) ∧
    (48 * 48 - 4 * 30 * 14 = 624) := by
  refine ⟨?_, by decide, by decide⟩
  have h1 := mul_sub_sq (5 * t) (4 * q)
  have c1 : (5 * t) * (5 * t) = 25 * (t * t) := by rw [mul_cp]; rfl
  have c2 : (5 * t) * (4 * q) = 20 * (t * q) := by rw [mul_cp]; rfl
  have c3 : (4 * q) * (4 * q) = 16 * (q * q) := by rw [mul_cp]; rfl
  rw [c1, c2, c3] at h1; omega
