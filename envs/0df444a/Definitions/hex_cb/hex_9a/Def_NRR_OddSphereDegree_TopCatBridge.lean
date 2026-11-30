-- Prove2me | Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
-- name    : NRR_OddSphereDegree_TopCatBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:30:05.051455+00:00
-- url     : https://prove2.me/theorems/cb9a033b-cecf-5215-85e8-af0bcd51f93e
-- title:
--   Top Cat Bridge
-- statement:
--   Definitions and structural lemmas for Top Cat Bridge, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
set_option autoImplicit true
noncomputable section
open CategoryTheory
namespace SphereOddDegree
noncomputable def topCatSphereHomeomorph (n : ℕ) :
    (TopCat.sphere.{u} n : Type u) ≃ₜ Sphere n :=
  Homeomorph.ulift
noncomputable def topCatSphereIso (n : ℕ) :
    TopCat.sphere.{0} n ≅ TopCat.of (Sphere n) :=
  TopCat.isoOfHomeo (topCatSphereHomeomorph n)
noncomputable def toTopCatSphereMap {n m : ℕ} (f : C(Sphere n, Sphere m)) :
    TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} m :=
  (topCatSphereIso n).hom ≫ TopCat.ofHom f ≫ (topCatSphereIso m).inv
end SphereOddDegree


