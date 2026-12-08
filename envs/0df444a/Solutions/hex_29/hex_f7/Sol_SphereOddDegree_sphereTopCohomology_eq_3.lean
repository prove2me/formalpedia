-- Prove2me | solution 3 for SphereOddDegree.sphereTopCohomology_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:19.852207+00:00
-- url     : https://prove2.me/submissions/06272666-5b30-49f5-bbdc-8a4b3f2b2f33

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (n : ℕ) : sphereTopCohomology n = sphereCohomology n n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sphereTopCohomology; try unfold sphereCohomology; first | rfl | omega | ring | norm_num | simp_all | grind)
