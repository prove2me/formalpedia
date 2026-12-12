-- Prove2me | solution 1 for CliffordSchurWeyl.thm42_rank1_disjoint_support_parabola_and_ratios
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:38:10.26351+00:00
-- url     : https://prove2.me/submissions/dba94846-820b-4f28-a9a8-8f4283753526

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (t q : Int) :
    (2 * (12 * ((q - t) * (q - t)) + 3 * (t * t)) - 9 * (q * q) =
     3 * (10 * (t * t) - 16 * (t * q) + 5 * (q * q))) ∧
    (243 * 4 < 27 * 40 ∧ 27 * 10 < 81 * 4 ∧ 81 * 16 < 135 * 10 ∧ 135 < 9 * 16) := by
  refine ⟨?_, by decide⟩
  rw [mul_sub_sq q t]
  have c1 : q * t = t * q := Int.mul_comm _ _
  rw [c1]; omega
