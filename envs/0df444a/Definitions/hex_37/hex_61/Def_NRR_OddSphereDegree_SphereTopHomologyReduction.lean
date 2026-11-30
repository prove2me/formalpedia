-- Prove2me | Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
-- name    : NRR_OddSphereDegree_SphereTopHomologyReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:08:26.668939+00:00
-- url     : https://prove2.me/theorems/376107d5-6e6e-5c48-8cda-a144b35aa573
-- title:
--   Sphere Top Homology Reduction
-- statement:
--   Definitions and structural lemmas for Sphere Top Homology Reduction, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
namespace SphereOddDegree
structure SphereSuspensionTower where
  /-- The base identification `H₁(S¹; ℤ) ≅ ℤ`. -/
  base : SphereTopHomologyIso 1
  /-- The top-degree suspension isomorphism `Hₙ₊₁(Sⁿ⁺¹; ℤ) ≅ Hₙ(Sⁿ; ℤ)`,
 for every `n ≥ 1`. -/
  step : ∀ n : ℕ, 1 ≤ n → (sphereTopHomologyℤ (n + 1) ≅ sphereTopHomologyℤ n)
namespace SphereSuspensionTower
variable (T : SphereSuspensionTower)
def isoSucc (k : ℕ) : SphereTopHomologyIso (k + 1) :=
  Nat.rec T.base (fun j ih => (T.step (j + 1) (by omega)) ≪≫ ih) k
def iso : ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n
  | (k + 1), _ => T.isoSucc k
end SphereSuspensionTower
structure SphereOrientationPos where
  /-- The identification `Hₙ(Sⁿ; ℤ) ≅ ℤ` in each dimension `n ≥ 1`. -/
  iso : ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n
namespace SphereOrientationPos
variable (o : SphereOrientationPos)
def degree {n : ℕ} (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) : ℤ :=
  degreeOfIso (o.iso n hn) f
end SphereOrientationPos
def SphereSuspensionTower.orientation (T : SphereSuspensionTower) :
    SphereOrientationPos :=
  ⟨T.iso⟩
open Limits
noncomputable def sphere0_H0_iso_coprod :
    sphereTopHomologyℤ 0 ≅ ∐ (fun _ : (TopCat.sphere.{0} 0 : Type) ↦ ModuleCat.of ℤ ℤ) :=
  singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.sphere.{0} 0)
end SphereOddDegree


