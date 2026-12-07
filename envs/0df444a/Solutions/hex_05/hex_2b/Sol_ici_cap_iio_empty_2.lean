-- Prove2me | solution 2 for ici_cap_iio_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:34.813483+00:00
-- url     : https://prove2.me/submissions/c09e0767-ac50-4f28-9417-f91906f8ce67

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set
theorem solution (y : Real) : (Ici y ∩ Iio y) = ∅ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
