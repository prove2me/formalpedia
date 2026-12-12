-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T12_even_t_residual_degree_vertex_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:46:31.713074+00:00
-- url     : https://prove2.me/submissions/08aa22f9-7e78-437f-ad86-3861fb39a51b

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w r nG : Nat)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (hn : 2 * r + 1 ≤ nG)
    (heq13 : (w - 1) * nG ≤ (w + r - 1) * (nG - (2 * r + 1))) :
    (2 * r + 1) * (w + r - 1) ≤ r * nG := by
  have hsub : (w + r - 1) * (nG - (2 * r + 1)) = (w + r - 1) * nG - (w + r - 1) * (2 * r + 1) :=
    Nat.mul_sub_left_distrib _ _ _
  have hsplit : (w + r - 1) * nG = (w - 1) * nG + r * nG := by
    have : w + r - 1 = (w - 1) + r := by omega
    rw [this, Nat.add_mul]
  have hle : (w + r - 1) * (2 * r + 1) ≤ (w + r - 1) * nG := Nat.mul_le_mul_left _ hn
  rw [Nat.mul_comm (2 * r + 1) (w + r - 1)]
  omega
