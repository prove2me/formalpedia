-- Prove2me | solution 1 for ULHC.planar_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:10:33.388165+00:00
-- url     : https://prove2.me/submissions/aa4b687f-4cb0-413e-a35d-b2611b172f7d

import Definitions.hex_75.hex_97.Def_ULHC_Iso
import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_3f.hex_26.Thm_ULHC_planar_cell
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (G : Finset Edge) (c : Pt) (h1 : lat1 c .r ∉ G) (h2 : back c .r ∉ G)
    (h3 : Conn G (front1 c .r) (back2 c .r)) (h4 : Conn G (front2 c .r) (back1 c .r))
    (h5 : ¬ Conn G (back1 c .r) (front1 c .r)) : False := by
  obtain ⟨x, y⟩ := c
  simp only [lat1, back, sideEdge, Side.opp, front1, back1, back2, front2] at *
  exact planar_cell G x y h1 h2 h3 h4 h5
end ULHC
