-- Prove2me | solution 1 for ULHC.cellJ_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:59:53.024587+00:00
-- url     : https://prove2.me/submissions/52c69a7f-35ff-4e4d-9deb-a540deb36e81

import Definitions.hex_f2.hex_47.Def_ULHC_NearGeo
import Definitions.hex_9a.hex_46.Def_ULHC_NearChain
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
theorem _root_.solution (z : Pt) (tf : Side) (i j : ℕ) : cellJ (cellJ z tf i) tf j = cellJ z tf (i + j) := by
  obtain ⟨x, y⟩ := z
  cases tf <;> simp only [cellJ, Nat.cast_add] <;> ring_nf
end ULHC
