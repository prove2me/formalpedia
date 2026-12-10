-- Prove2me | solution 1 for YMGWWPhase.fact_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:48:53.387546+00:00
-- url     : https://prove2.me/submissions/cad38265-7947-49a1-ac19-2c85225d478a

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution (a b : Nat) (h : a <= b) : fact a <= fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [fact]
    have h1 : 1 * fact m <= (m + 1) * fact m := Nat.mul_le_mul_right (fact m) (by omega)
    omega
