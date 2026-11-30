-- Prove2me | solution 1 for ULHC.front_end_after
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:44:20.129182+00:00
-- url     : https://prove2.me/submissions/d8ff7bd3-bf81-4624-926f-4132a8e71616

import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Theorems.hex_a1.hex_b0.Thm_ULHC_mem_after
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_60.hex_a1.Thm_ULHC_nOn_front_last
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {F : Finset Edge} {c : Pt} {s : Side} {k : ℕ}
  (hk : k % 2 = 0) (hpat : StripPat F c s (k + 2))
include hk hpat
namespace ULHC
theorem _root_.solution : front (cellJ c s (k + 1)) s ∈ flipCol F c s (k + 2) := by
  rw [mem_after, nOn_front_last c s (k + 1), hpat.2.2 (k + 1) (by omega)]
  simp; omega
end ULHC
