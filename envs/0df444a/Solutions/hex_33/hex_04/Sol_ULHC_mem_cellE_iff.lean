-- Prove2me | solution 1 for ULHC.mem_cellE_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:31:23.539728+00:00
-- url     : https://prove2.me/submissions/f047910d-d682-488e-bcd3-10fd95670b77

import Definitions.hex_5e.hex_0f.Def_ULHC_V2
import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Theorems.hex_3f.hex_4c.Thm_ULHC_hi_eq_iff
import Theorems.hex_36.hex_21.Thm_ULHC_lo_eq_iff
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
namespace ULHC
theorem _root_.solution (e : Edge) (c : Pt) : e ∈ cellE c ↔ (e.hi = c ∨ e.lo = c) := by
  rw [hi_eq_iff, lo_eq_iff]; simp [cellE]; tauto
end ULHC
