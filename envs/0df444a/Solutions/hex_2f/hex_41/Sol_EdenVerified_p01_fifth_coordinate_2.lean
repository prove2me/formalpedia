-- Prove2me | solution 2 for EdenVerified.p01_fifth_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:48:49.90799+00:00
-- url     : https://prove2.me/submissions/f735e868-ed50-4369-993f-3a0417ae7eab

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
theorem solution (c t : ℝ) (p : PhaseSpace) :
    evolution c t p 4 = Real.exp (-c*t)*p 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
