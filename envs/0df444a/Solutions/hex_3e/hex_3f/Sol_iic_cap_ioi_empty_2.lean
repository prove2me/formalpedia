-- Prove2me | solution 2 for iic_cap_ioi_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:34.784374+00:00
-- url     : https://prove2.me/submissions/57560cd5-101e-4702-b8ff-52e244bdb14a

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set
theorem solution (y : Real) : (Iic y ∩ Ioi y) = ∅ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
