-- Prove2me | solution 3 for QseriesFormalization.Ch10.eps_maps_shB2_to_shB3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:13.629715+00:00
-- url     : https://prove2.me/submissions/2897750c-e82d-41bc-b20e-fc2c8bc8364a

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : PhiInt.eps * shB2 = shB3 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PhiInt.eps; try unfold shB2; try unfold shB3; first | rfl | ring | abel | norm_num | simp_all | grind)
