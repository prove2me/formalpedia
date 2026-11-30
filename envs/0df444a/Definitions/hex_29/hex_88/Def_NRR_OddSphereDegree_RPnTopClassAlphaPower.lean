-- Prove2me | Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
-- name    : NRR_OddSphereDegree_RPnTopClassAlphaPower
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:37:24.526612+00:00
-- url     : https://prove2.me/theorems/2988c745-279d-53ea-b77c-a20c9452b40a
-- title:
--   RPn Top Class Alpha Power
-- statement:
--   Definitions and structural lemmas for RPn Top Class Alpha Power, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_a1.hex_de.Thm_SphereOddDegree_modelAlpha_pow_top_ne_zero

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
noncomputable def rpTopCohomology (n : ℕ) : ModuleCat.{0} (ZMod 2) := rpCohomology n n
noncomputable def sphereTopCohomology (n : ℕ) : ModuleCat.{0} (ZMod 2) := sphereCohomology n n
noncomputable def rpTopPullback {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    rpTopCohomology n ⟶ rpTopCohomology n :=
  inducedOnRPPullback f hf n
instance (n : ℕ) : Nontrivial (RPnCohomologyRingModel n) :=
  nontrivial_of_ne _ _ (modelAlpha_pow_top_ne_zero n)
noncomputable def modelTopClass (n : ℕ) : RPnCohomologyRingModel n := modelAlpha n ^ n
scoped notation:75 φ:75 " ^⌣ " n:76 => cochainPow φ n
end SphereOddDegree


