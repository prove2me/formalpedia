-- Prove2me | solution 2 for HeisenbergSU3Chasms.s2_dge5_tree_schur_sos_and_tight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:08:16.940769+00:00
-- url     : https://prove2.me/submissions/12f1e1f2-7b12-4454-a681-9c5cd6335256

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg

open HeisenbergSU3Chasms

theorem solution (x1 x2 z1 z2 : Rat) :
    let Q := (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) - 2 * (x1*x1 + x2*x2 + z1*z1 + z2*z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    Q - (-2) * N = (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) ∧
    0 ≤ Q - (-2) * N ∧
    ((1 + (-1) + 0 + 0) * (1 + (-1) + 0 + 0) - 2 * 2 = (-2 : Rat) * 2) := by
  refine ⟨by grind, ?_, by grind⟩
  have hid : ((x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) - 2 * (x1*x1 + x2*x2 + z1*z1 + z2*z2)) -
      (-2) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) = (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) := by grind
  rw [hid]
  exact rat_sq_nonneg (x1 + x2 + z1 + z2)
