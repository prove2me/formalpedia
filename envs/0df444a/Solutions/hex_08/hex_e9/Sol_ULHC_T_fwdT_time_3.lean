-- Prove2me | solution 3 for ULHC.T.fwdT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:13.35948+00:00
-- url     : https://prove2.me/submissions/a575346a-d3da-49f1-9f9a-353892053512

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_46.hex_af.Def_ULHC_CostTwoFactor
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
set_option autoImplicit true
open ULHC ULHC.T
open Finset TF
theorem solution (V : Finset Pt) (F : Finset Edge) (u : Pt) (e : Edge) : (fwdT V F u e).time = 7 := by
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
  | (try unfold fwdT; try unfold time; first | rfl | ring | abel | norm_num | simp_all | grind)
