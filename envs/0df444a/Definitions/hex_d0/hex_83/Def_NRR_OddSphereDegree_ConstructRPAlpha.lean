-- Prove2me | Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
-- name    : NRR_OddSphereDegree_ConstructRPAlpha
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T12:57:19.174907+00:00
-- url     : https://prove2.me/theorems/d0835956-360d-53d4-bc91-9131f9ef0704
-- title:
--   Construct RPAlpha
-- statement:
--   Definitions and structural lemmas for Construct RPAlpha, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Theorems.hex_a7.hex_83.Thm_SphereOddDegree_kroneckerMap_surjective

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
namespace SphereOddDegree
noncomputable def rpAlphaOfFunctional (n : ℕ)
    (g : homologyZMod2 (TopCat.of (RP n)) 1 →ₗ[ZMod 2] ZMod 2) :
    rpCohomology n 1 :=
  Classical.choose (kroneckerMap_surjective (TopCat.of (RP n)) 1 g)
structure MonodromyFunctional (n : ℕ) where
  /-- The `ZMod 2`-valued functional on `H₁(RPⁿ; F₂)`. -/
  g : homologyZMod2 (TopCat.of (RP n)) 1 →ₗ[ZMod 2] ZMod 2
  /-- Invariance under the homology pushforward of every descended odd map. -/
  invariant : ∀ (f : C(Sphere n, Sphere n)) (hf : IsOddMap f),
    g.comp (homologyPushZMod2 (TopCat.ofHom (inducedOnRP f hf)) 1).hom = g
noncomputable def rpAlpha (n : ℕ) (m : MonodromyFunctional n) : rpCohomology n 1 :=
  rpAlphaOfFunctional n m.g
end SphereOddDegree


