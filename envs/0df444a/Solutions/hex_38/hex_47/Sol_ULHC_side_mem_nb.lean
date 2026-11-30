-- Prove2me | solution 1 for ULHC.side_mem_nb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:33:08.760091+00:00
-- url     : https://prove2.me/submissions/ec57926d-aba1-400d-8dbd-62ee4c0bd54f

import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
import Definitions.hex_60.hex_f3.Def_ULHC_Stacked
import Definitions.hex_f2.hex_47.Def_ULHC_NearGeo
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
theorem _root_.solution (c : Pt) (tf : Side) : sideEdge c tf ∈ cellE (nb c tf) := by
  obtain ⟨x, y⟩ := c
  cases tf <;> simp [cellE, sideEdge, nb, bot, top, lft, rgt]
end ULHC
