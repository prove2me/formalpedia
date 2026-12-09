-- Prove2me | solution 1 for CoherenceMaintenanceV2.operational_total_power_cut_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:48:22.851508+00:00
-- url     : https://prove2.me/submissions/3d357feb-5181-46fe-81d5-861be8d7604c

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (pMin pAvail kBT_sigma0 : Int)
    (hTier1 : pMin ≥ kBT_sigma0)
    (hBudget : pAvail < kBT_sigma0) :
    pMin > pAvail := by
  omega
