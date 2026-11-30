-- Prove2me | solution 1 for ULHC.pair_cells
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:19:48.198952+00:00
-- url     : https://prove2.me/submissions/7ff822a1-791f-42b3-a42c-ebc8af5e5899

import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Theorems.hex_10.hex_2c.Thm_ULHC_cellE_frame
import Theorems.hex_76.hex_cf.Thm_ULHC_symmDiff_cells_frame
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_df.hex_0c.Thm_ULHC_back_nb
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
namespace ULHC
theorem _root_.solution (c : Pt) (s : Side) :
    symmDiff (cellE (nb c s)) (cellE c) =
      {back c s, lat1 c s, lat2 c s, front (nb c s) s, lat1 (nb c s) s, lat2 (nb c s) s} := by
  apply symmDiff_cells_frame (f := front c s)
  · rw [cellE_frame (nb c s) s, back_nb]
  · rw [cellE_frame c s]
  · obtain ⟨x, y⟩ := c
    cases s <;> simp [cellE, back, lat1, lat2, nb, sideEdge, Side.opp, bot, top, lft, rgt] <;>
      omega
  · obtain ⟨x, y⟩ := c
    cases s <;> simp [cellE, front, lat1, lat2, nb, sideEdge, bot, top, lft, rgt] <;> omega
end ULHC
