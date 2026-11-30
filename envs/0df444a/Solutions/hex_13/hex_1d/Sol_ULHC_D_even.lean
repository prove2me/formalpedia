-- Prove2me | solution 1 for ULHC.D_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:41:04.505803+00:00
-- url     : https://prove2.me/submissions/e3cf4409-deed-421f-8023-e1e5cf041e9d

import Definitions.hex_df.hex_9a.Def_ULHC_Arcs
import Definitions.hex_6d.hex_d4.Def_ULHC_D
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (F H : Finset Edge) (c : Pt) : 2 ∣ D F H c := by
  unfold D pot
  apply Finset.dvd_sum
  intro e _
  unfold wD wb
  split_ifs <;> simp
end ULHC
