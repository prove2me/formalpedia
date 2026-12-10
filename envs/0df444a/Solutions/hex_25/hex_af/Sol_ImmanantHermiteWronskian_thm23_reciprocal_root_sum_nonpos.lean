-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm23_reciprocal_root_sum_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:37:59.584901+00:00
-- url     : https://prove2.me/submissions/6cc642df-7094-4b91-86a5-e5939c16f2ce

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (a0 b0 r : Nat) (hba : a0 ≤ b0) :
    (a0 : Int) - (b0 : Int) ≤ 0 ∧ 0 < 2 * r + 1 := by
  exact ⟨by omega, by omega⟩
