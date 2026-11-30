-- Prove2me | solution 1 for ULHC.twoFactor_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:00:19.868807+00:00
-- url     : https://prove2.me/submissions/889c5084-2fe8-46a9-8c1c-ea9ec28b19ad

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Theorems.hex_e2.hex_12.Thm_ULHC_TF_augLoop_final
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
open TF
namespace ULHC
theorem _root_.solution {V : Finset Pt} {F : Finset Edge} (h : twoFactor V = some F) :
    Deg2 V F := by
  dsimp only [twoFactor] at h
  split_ifs at h with hall
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨(augLoop_final V).1.1, hall⟩
end ULHC
