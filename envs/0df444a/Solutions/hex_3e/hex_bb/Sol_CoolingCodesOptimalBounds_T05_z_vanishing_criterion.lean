-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T05_z_vanishing_criterion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:44:32.007298+00:00
-- url     : https://prove2.me/submissions/4d8fb0e3-046f-470d-bf71-304d63d507c2

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w x : Nat) :
    zClosedForm w x = 0 ↔
      x = (x / (w - 1)) * (w - 1) ∨ (x / (w - 1) + 1) * (w - 2) ≤ x := by
  unfold zClosedForm
  have h := Nat.div_mul_le_self x (w - 1)
  simp only
  generalize x / (w - 1) = p at *
  generalize p * (w - 1) = a at *
  generalize (p + 1) * (w - 2) = b at *
  omega
