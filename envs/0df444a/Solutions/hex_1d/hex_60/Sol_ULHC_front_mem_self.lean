-- Prove2me | solution 1 for ULHC.front_mem_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:26:09.005407+00:00
-- url     : https://prove2.me/submissions/29b2ed29-45da-486b-b1ea-7aad242b7d1f

import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Theorems.hex_10.hex_2c.Thm_ULHC_cellE_frame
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
open Finset Classical
variable (c : Pt) (s : Side)
namespace ULHC
theorem _root_.solution (j : ℕ) : front (cellJ c s j) s ∈ cellE (cellJ c s j) := by
  rw [cellE_frame _ s]; simp
end ULHC
