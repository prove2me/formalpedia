-- Prove2me | solution 2 for SphereOddDegree.rpTopCohomology_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:59.322287+00:00
-- url     : https://prove2.me/submissions/51fe613c-1c94-49b7-832f-492b870de359

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (n : ℕ) : rpTopCohomology n = rpCohomology n n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
