-- Prove2me | solution 1 for MimoFirCalibration.qEq_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:57:35.117976+00:00
-- url     : https://prove2.me/submissions/c038a4fd-62da-4894-81f0-b233f4e83b21

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_06.hex_8d.Thm_MimoFirCalibration_qDen_ne_zero

open MimoFirCalibration

theorem solution {a b c : Q} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (b.den : Int) ≠ 0 := qDen_ne_zero b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1
