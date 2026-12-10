-- Prove2me | Definitions.hex_39.hex_0b.Def_ThreeSumProbeMathlibOnly
-- name    : ThreeSumProbeMathlibOnly
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T19:27:43.514839+00:00
-- url     : https://prove2.me/theorems/390b6b99-f6a3-5606-82dd-ce0550754831
-- title:
--   ThreeSum probe: Mathlib-only definition (real and natural notation)
-- statement:
--   Probe definition: the real number $1$, recorded as a Mathlib-only definition to test that Mathlib imports are honoured for this campaign.
-- source:
--   Gate-18 probe per wave6/threesum/report.md Continuation-6 (ADDENDUM for Gate-18).

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Notation
set_option autoImplicit false
def ThreeSumProbeMathlibOnlyVal : ℝ := 1
theorem ThreeSumProbeMathlibOnlyOk : (ThreeSumProbeMathlibOnlyVal : ℝ) = 1 := rfl


