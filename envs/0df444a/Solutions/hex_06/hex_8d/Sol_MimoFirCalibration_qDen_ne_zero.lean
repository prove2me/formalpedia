-- Prove2me | solution 1 for MimoFirCalibration.qDen_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:56:55.186388+00:00
-- url     : https://prove2.me/submissions/8cffc190-bac2-494f-9d4e-67857c10dea4

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_a2.hex_c5.Thm_MimoFirCalibration_qDen_pos_int

open MimoFirCalibration

theorem solution (a : Q) : (a.den : Int) ≠ 0 := by
  have := qDen_pos_int a; omega
