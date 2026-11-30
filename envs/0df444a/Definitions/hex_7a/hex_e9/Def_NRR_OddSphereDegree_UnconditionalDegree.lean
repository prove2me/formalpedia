-- Prove2me | Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
-- name    : NRR_OddSphereDegree_UnconditionalDegree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:33:45.249669+00:00
-- url     : https://prove2.me/theorems/7ae99137-2fe2-5b0b-93c9-85a91f409ae9
-- title:
--   Unconditional Degree
-- statement:
--   Definitions and structural lemmas for Unconditional Degree, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
structure SphereDegreeSetup where
  /-- The positive top-homology orientation `Hₙ(Sⁿ; ℤ) ≅ ℤ` (`n ≥ 1`). -/
  orientation : SphereOrientationPos
  /-- The algebraic prism operator for homotopy invariance of singular homology. -/
  prism : SingularPrismOperator
namespace SphereDegreeSetup
variable (S : SphereDegreeSetup)
def degree {n : ℕ} (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) : ℤ :=
  S.orientation.degree hn f
def degreeTopCat {n : ℕ} (hn : 1 ≤ n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) : ℤ :=
  degreeOfIsoTop (S.orientation.iso n hn) g
end SphereDegreeSetup
def SphereSuspensionTower.degreeSetup (T : SphereSuspensionTower)
    (prism : SingularPrismOperator) : SphereDegreeSetup where
  orientation := T.orientation
  prism := prism
end SphereOddDegree


