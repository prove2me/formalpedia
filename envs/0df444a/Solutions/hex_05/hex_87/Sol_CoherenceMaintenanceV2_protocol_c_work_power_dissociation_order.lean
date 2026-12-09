-- Prove2me | solution 1 for CoherenceMaintenanceV2.protocol_c_work_power_dissociation_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:49:11.163915+00:00
-- url     : https://prove2.me/submissions/113a8644-ac1a-4845-8604-0901d53b52ef

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (wA wB pA pB : Int)
    (hW : wA > wB)
    (hP : pA < pB) :
    wA > wB ∧ pA < pB := by
  exact ⟨hW, hP⟩
