-- Prove2me | Definitions.hex_70.hex_75.Def_NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
-- name    : NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:19:39.334507+00:00
-- url     : https://prove2.me/theorems/7075104c-5e88-5510-9264-c537b7a203c1
-- title:
--   Reduced To Unreduced Sphere Top Homology
-- statement:
--   Definitions and structural lemmas for Reduced To Unreduced Sphere Top Homology, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ReducedToUnreducedSphereTopHomology.lean

import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.Algebra.Category.ModuleCat.Abelian
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace SphereOddDegree
def toPUnit (X : TopCat.{0}) : X ⟶ TopCat.of (PUnit : Type) :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
def reducedSingularHomologyℤ (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  kernel ((singularHomologyℤ n).map (toPUnit X))
theorem isZero_singularHomologyℤ_punit_of_pos (n : ℕ) (hn : 1 ≤ n) :
    IsZero ((singularHomologyℤ n).obj (TopCat.of (PUnit : Type))) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of (PUnit : Type)) (by omega)
def reducedToUnreducedIsoOfIsZero (n : ℕ) (X : TopCat.{0})
    (hpt : IsZero ((singularHomologyℤ n).obj (TopCat.of (PUnit : Type)))) :
    reducedSingularHomologyℤ n X ≅ (singularHomologyℤ n).obj X :=
  kernelIsoOfEq (hpt.eq_of_tgt _ 0) ≪≫ kernelZeroIsoSource
def reducedToUnreducedIso (n : ℕ) (hn : 1 ≤ n) (X : TopCat.{0}) :
    reducedSingularHomologyℤ n X ≅ (singularHomologyℤ n).obj X :=
  reducedToUnreducedIsoOfIsZero n X (isZero_singularHomologyℤ_punit_of_pos n hn)
def sphereTopHomologyIso_of_reduced {n : ℕ} (hn : 1 ≤ n)
    (e : reducedSingularHomologyℤ n (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ) :
    SphereTopHomologyIso n :=
  (reducedToUnreducedIso n hn (TopCat.sphere.{0} n)).symm ≪≫ e
def sphereTopHomologyIsoPos_of_reducedSphereHomology
    (red : ∀ n : ℕ, 1 ≤ n →
      (reducedSingularHomologyℤ n (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)) :
    ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n :=
  fun n hn => sphereTopHomologyIso_of_reduced hn (red n hn)
def sphereOrientationPos_of_reducedSphereHomology
    (red : ∀ n : ℕ, 1 ≤ n →
      (reducedSingularHomologyℤ n (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)) :
    SphereOrientationPos :=
  ⟨sphereTopHomologyIsoPos_of_reducedSphereHomology red⟩
end SphereOddDegree


