-- Prove2me | solution 1 for CoherenceMaintenanceV2.coherence_power_under_diagonal_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:00:38.265081+00:00
-- url     : https://prove2.me/submissions/5d0359c7-82b0-4f6a-a257-3581fd238cbb

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (pMin kBT_sigma kBT_cDot kBT_sigmaDiag : Int)
    (hTier1 : pMin ≥ kBT_sigma)
    (hSplit : kBT_sigma = kBT_cDot + kBT_sigmaDiag)
    (hContr : kBT_sigmaDiag ≥ 0) :
    pMin ≥ kBT_cDot := by
  omega
