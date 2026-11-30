-- Prove2me | solution 1 for ULHC.nbA_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:15:01.876819+00:00
-- url     : https://prove2.me/submissions/d07c5a64-ce23-44b2-9a56-52bfc761ab9e

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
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
theorem _root_.solution (d : Pt) (s : Side) : nb d (latA s) ≠ d := by
  obtain ⟨x, y⟩ := d; cases s <;> simp [nb, latA]
end ULHC
