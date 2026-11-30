-- Prove2me | solution 1 for ULHC.frame_opp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:59:21.677885+00:00
-- url     : https://prove2.me/submissions/ae400230-1c76-4aef-a5c3-9ac4a7bc4a5b

import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
import Theorems.hex_94.hex_53.Thm_ULHC_lat1_eq
import Theorems.hex_b2.hex_ea.Thm_ULHC_lat2_eq
import Theorems.hex_99.hex_3b.Thm_ULHC_latA_opp
import Theorems.hex_72.hex_89.Thm_ULHC_latB_opp
import Theorems.hex_d2.hex_ff.Thm_ULHC_opp_opp


set_option autoImplicit true
open ULHC
open Finset
variable (d : Pt) (s : Side)
namespace ULHC
theorem _root_.solution : lat1 d s.opp = lat1 d s ∧ lat2 d s.opp = lat2 d s ∧
    back d s.opp = front d s ∧ front d s.opp = back d s := by
  refine ⟨by rw [lat1_eq, lat1_eq, latA_opp], by rw [lat2_eq, lat2_eq, latB_opp], ?_, rfl⟩
  show sideEdge d s.opp.opp = sideEdge d s
  rw [opp_opp]
end ULHC
