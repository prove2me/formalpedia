-- Prove2me | solution 1 for Airr_9DVAC2.euler_four_cycle_forbids_three_triangles
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:46:09.809863+00:00
-- url     : https://prove2.me/submissions/91e70b27-b68a-4316-b12c-70d632e60dcd

import Theorems.hex_a3.hex_46.Thm_Airr_9DVAC2_mul2_add_four
import Theorems.hex_d7.hex_f3.Thm_Airr_9DVAC2_odd_ne_even

open Airr_9DVAC2

theorem solution :
    ∀ e_int : Nat, 3 * 3 ≠ 4 + 2 * e_int := by
  intro e_int h
  rw [mul2_add_four] at h
  exact odd_ne_even 4 (2 + e_int) h
