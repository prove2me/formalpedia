-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5PB0_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:48:23.169307+00:00
-- url     : https://prove2.me/submissions/4d916807-86f2-4c8d-a473-0119bc84b2d7

import Definitions.hex_d3.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5PB0_all
import Theorems.hex_99.hex_c0.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5PB0_w0

open PinwheelDensity.ExactRange.Cover in
theorem solution : btOK certM5PB0All = true := by
  have h : ∀ l r : BT, btOK (nd l r) = (btOK l && btOK r) := fun _ _ => rfl
  simp only [certM5PB0All, h, certOK_m5PB0_w0, Bool.and_self]
