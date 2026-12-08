-- Prove2me | solution 3 for SphereOddDegree.rpAlpha_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:50.457826+00:00
-- url     : https://prove2.me/submissions/de70dc02-2fe4-4f61-bf45-10d8a03d4e4e

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
theorem solution (n : ℕ) (m : MonodromyFunctional n) :
    rpAlpha n m = rpAlphaOfFunctional n m.g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rpAlpha; try unfold rpAlphaOfFunctional; try unfold m.g; first | rfl | simp_all | ring | omega | grind | aesop)
