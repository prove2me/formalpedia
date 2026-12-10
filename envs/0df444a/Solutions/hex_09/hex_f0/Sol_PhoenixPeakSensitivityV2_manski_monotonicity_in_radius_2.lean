-- Prove2me | solution 2 for PhoenixPeakSensitivityV2.manski_monotonicity_in_radius
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:50:01.541746+00:00
-- url     : https://prove2.me/submissions/448deb93-54cc-4d65-957b-eb9640715714

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_76.hex_81.Thm_PhoenixPeakSensitivityV2_windowMaxOverRadius_mono

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (refSum epsLo : Int)
    (t0 W Δ1 Δ2 : Nat) (hle : Δ1 ≤ Δ2) :
    refSum - epsLo - windowMaxOverRadius p t0 W Δ2 ≤
    refSum - epsLo - windowMaxOverRadius p t0 W Δ1 := by
  have hm := windowMaxOverRadius_mono p t0 W Δ1 Δ2 hle
  omega
