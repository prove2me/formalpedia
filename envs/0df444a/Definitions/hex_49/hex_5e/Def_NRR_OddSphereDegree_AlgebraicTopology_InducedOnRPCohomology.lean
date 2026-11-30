-- Prove2me | Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
-- name    : NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:31:20.502109+00:00
-- url     : https://prove2.me/theorems/495e958e-c343-5525-b54f-ae701c6891e0
-- title:
--   Induced On RPCohomology
-- statement:
--   Definitions and structural lemmas for Induced On RPCohomology, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
noncomputable def rpCohomology (n k : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (singularCohomologyZMod2 k).obj (Opposite.op (TopCat.of (RP n)))
noncomputable def sphereCohomology (n k : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (singularCohomologyZMod2 k).obj (Opposite.op (TopCat.of (Sphere n)))
noncomputable def inducedOnRPPullback {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (k : ℕ) : rpCohomology n k ⟶ rpCohomology n k :=
  (singularCohomologyZMod2 k).map (TopCat.ofHom (inducedOnRP f hf)).op
noncomputable def projPullback (n k : ℕ) : rpCohomology n k ⟶ sphereCohomology n k :=
  (singularCohomologyZMod2 k).map (TopCat.ofHom (proj n)).op
noncomputable def spherePullback {n : ℕ} (f : C(Sphere n, Sphere n)) (k : ℕ) :
    sphereCohomology n k ⟶ sphereCohomology n k :=
  (singularCohomologyZMod2 k).map (TopCat.ofHom f).op
end SphereOddDegree


