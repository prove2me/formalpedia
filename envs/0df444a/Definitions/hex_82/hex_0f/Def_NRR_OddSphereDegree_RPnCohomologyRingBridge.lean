-- Prove2me | Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
-- name    : NRR_OddSphereDegree_RPnCohomologyRingBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:44:58.493461+00:00
-- url     : https://prove2.me/theorems/820f1ad1-4989-4885-a481-c1be5d939f13
-- title:
--   RPn Cohomology Ring Bridge
-- statement:
--   Definitions and structural lemmas for RPn Cohomology Ring Bridge, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
structure RPnCohomologyToModelHom (n : ℕ) where
  /-- The graded map `Hᵏ(RPⁿ; F₂) → F₂[α]/(αⁿ⁺¹)` in each cohomological degree. -/
  toFun : (k : ℕ) →
    (cohomologyZMod2 (TopCat.of (RP n)) k →ₗ[ZMod 2] RPnCohomologyRingModel n)
  /-- The unit class `1 ∈ H⁰(RPⁿ; F₂)` is sent to `1` in the model ring. -/
  map_one' : toFun 0 (oneZMod2 (TopCat.of (RP n))) = 1
  /-- Multiplicativity across degrees for the cohomology cup product. -/
  map_cup' : ∀ {p q : ℕ} (a : cohomologyZMod2 (TopCat.of (RP n)) p)
      (b : cohomologyZMod2 (TopCat.of (RP n)) q),
      toFun (p + q) (cupZMod2 a b) = toFun p a * toFun q b
  /-- The chosen degree-one cohomology class `α ∈ H¹(RPⁿ; F₂)`. -/
  alpha : cohomologyZMod2 (TopCat.of (RP n)) 1
  /-- `α` is carried to the model generator `modelAlpha n`. -/
  alpha_spec : toFun 1 alpha = modelAlpha n
namespace RPnCohomologyToModelHom
variable {n : ℕ}
end RPnCohomologyToModelHom
structure RPnCohomologyRingModelEmbedding (n : ℕ) extends RPnCohomologyToModelHom n where
  /-- Each graded component `Hᵏ(RPⁿ; F₂) → F₂[α]/(αⁿ⁺¹)` is injective. -/
  injective : ∀ k, Function.Injective (toFun k)
end SphereOddDegree


