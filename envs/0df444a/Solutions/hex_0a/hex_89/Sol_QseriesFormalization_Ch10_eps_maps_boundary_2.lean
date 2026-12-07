-- Prove2me | solution 2 for QseriesFormalization.Ch10.eps_maps_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:09.37415+00:00
-- url     : https://prove2.me/submissions/26ddd270-b365-47ef-9c04-9420b39b47b3

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : PhiInt.eps * PhiInt.mk (-1) 2 = PhiInt.mk 1 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
