-- Prove2me | solution 2 for SLkWildCore.discharging_global_two_fifths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:21:10.026911+00:00
-- url     : https://prove2.me/submissions/449a58ad-2f41-4875-8666-dd483f639592

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (w u : Nat) (h : 20 * w ≤ 8 * w + 8 * u) :
    5 * w ≤ 2 * (w + u) := by
  omega
