-- Prove2me | solution 1 for ULHC.alt_of_lats
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:54:04.904643+00:00
-- url     : https://prove2.me/submissions/659c06fe-6ae1-460d-a3eb-0cf028f7ae16

import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_5e.hex_e6.Def_ULHC_Cr2
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_94.hex_53.Thm_ULHC_lat1_eq
import Theorems.hex_b2.hex_ea.Thm_ULHC_lat2_eq
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
namespace ULHC
theorem _root_.solution {F : Finset Edge} {u : Pt} {tf : Side} (l1 : lat1 u tf ∈ F) (l2 : lat2 u tf ∈ F)
    (b : back u tf ∉ F) (f : front u tf ∉ F) : Alt F u := by
  rw [lat1_eq] at l1; rw [lat2_eq] at l2
  simp only [back, front] at b f
  cases tf <;> simp only [latA, latB, sideEdge, Side.opp] at l1 l2 b f <;> unfold Alt <;> tauto
end ULHC
