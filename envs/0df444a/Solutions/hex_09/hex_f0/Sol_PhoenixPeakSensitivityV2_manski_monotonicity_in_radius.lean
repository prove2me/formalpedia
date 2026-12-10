-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.manski_monotonicity_in_radius
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:49:08.384671+00:00
-- url     : https://prove2.me/submissions/613967e0-c15d-48a4-8c13-62924d359acd

import Mathlib
import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (refSum epsLo : Int)
    (t0 W Δ1 Δ2 : Nat) (hle : Δ1 ≤ Δ2) :
    refSum - epsLo - windowMaxOverRadius p t0 W Δ2 ≤
    refSum - epsLo - windowMaxOverRadius p t0 W Δ1 := by
  have : windowMaxOverRadius p t0 W Δ1 ≤ windowMaxOverRadius p t0 W Δ2 := by
    induction Δ2, hle using Nat.le_induction with
    | base => exact le_refl _
    | succ n _ ih =>
      exact le_trans ih (by simp only [windowMaxOverRadius]; exact le_max_left _ _)
  omega
