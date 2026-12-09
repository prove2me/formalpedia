-- Prove2me | solution 1 for CoherenceMaintenanceV2.pythagorean_entropy_production_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:00:26.589356+00:00
-- url     : https://prove2.me/submissions/e703f08a-8cfd-424b-95f2-c1718e03316f

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (sigmaTotal cDotLoss sigmaDiag : Int)
    (hSplit : sigmaTotal = cDotLoss + sigmaDiag) :
    sigmaTotal - cDotLoss = sigmaDiag := by
  omega
