-- Prove2me | solution 2 for SphereOddDegree.sphereTopCohomology_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:41.893661+00:00
-- url     : https://prove2.me/submissions/3a5f48d0-1666-4d2a-95db-7edc0b2decc6

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (n : ℕ) : sphereTopCohomology n = sphereCohomology n n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
