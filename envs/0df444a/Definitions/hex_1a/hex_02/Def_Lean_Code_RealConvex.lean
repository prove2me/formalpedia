-- Prove2me | Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
-- name    : Lean_Code_RealConvex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:22:57.560236+00:00
-- url     : https://prove2.me/theorems/1a0207fa-4ed9-5a81-8aad-5f91d7ed119e
-- title:
--   Real Convex
-- statement:
--   Definitions and structural lemmas for Real Convex, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
namespace OlevskiiGram
def constraintPolytope {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) : Set (n → ℝ) :=
  {x | ∀ j, |realDot x (a j)| ≤ 1}
def activeConstraintVectors {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ) : Set (n → ℝ) :=
  {v | ∃ j, v = a j ∧ |realDot x (a j)| = 1}
def activeConstraintSpan {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ (activeConstraintVectors a x)
def activeConstraintIndexSet {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => |realDot x (a j)| = 1
def activeConstraintCount {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x : n → ℝ) : ℕ :=
  (activeConstraintIndexSet a x).card
def IsConstraintPolytopeMaximizer {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ) (x : n → ℝ) : Prop :=
  x ∈ constraintPolytope a ∧
    ∀ y : n → ℝ, y ∈ constraintPolytope a → Φ y ≤ Φ x
theorem realDot_add {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    realDot (x + y) z = realDot x z + realDot y z := by
  simp [realDot, add_mul, Finset.sum_add_distrib]
theorem realDot_smul {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    realDot (c • x) y = c * realDot x y := by
  simp [realDot, Finset.mul_sum, mul_assoc]
theorem realDot_add_right {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    realDot x (y + z) = realDot x y + realDot x z := by
  simp [realDot, mul_add, Finset.sum_add_distrib]
theorem realDot_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    realDot x (c • y) = c * realDot x y := by
  simp [realDot, Finset.mul_sum, mul_left_comm]
def realDotLinearFunctional {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun y := realDot x y
  map_add' y z := realDot_add_right x y z
  map_smul' c y := realDot_smul_right c x y
def dualRepresenter {ι : Type*} [Fintype ι]
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) : ι → ℝ := by
  classical
  exact fun i => φ (Pi.single i (1 : ℝ))
def constraintLinearMap {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) : (n → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x j := realDot x (a j)
  map_add' x y := by
    ext j
    exact realDot_add x y (a j)
  map_smul' c x := by
    ext j
    exact realDot_smul c x (a j)
def endpointTimeBound (u v : ℝ) : ℝ :=
  if 0 < v then (1 - u) / v else (-1 - u) / v
def realSymmPart {d : Type*} (A : Matrix d d ℝ) : Matrix d d ℝ :=
  fun i j => (A i j + A j i) / 2
def realRankOneCubeSet (d : Type*) : Set (Matrix d d ℝ) :=
  {R | ∃ q : d → ℝ, InRealUnitCube q ∧ R = realRankOne q}
def matrixToEuclidean {d : Type*} (A : Matrix d d ℝ) :
    EuclideanSpace ℝ (d × d) :=
  WithLp.toLp 2 (fun ij : d × d => A (Prod.fst ij) (Prod.snd ij))
def euclideanToMatrix {d : Type*} (v : EuclideanSpace ℝ (d × d)) :
    Matrix d d ℝ :=
  fun i j => v (i, j)
def realRankOneCubeEuclideanSet (d : Type*) :
    Set (EuclideanSpace ℝ (d × d)) :=
  Set.image (fun A : Matrix d d ℝ => matrixToEuclidean A)
    (realRankOneCubeSet d)
def barycentricImageSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Set E) (k : ℕ) : Set E :=
  {x | ∃ (w : Fin k → ℝ) (z : Fin k → E),
    w ∈ stdSimplex ℝ (Fin k) ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x}
def finiteBarycentricHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) : Set E :=
  ⋃ k : Fin (Module.finrank ℝ E + 2), barycentricImageSet s k.1
theorem realSymmetric_isHermitian
    {n : Type*} (A : Matrix n n ℝ) :
    RealSymmetric A → A.IsHermitian := by
  intro hA
  rw [Matrix.IsHermitian]
  ext i j
  exact hA j i
def HasPositivePartSupportFunction
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Apos : Matrix n n ℝ) : Prop :=
  (∀ G : Matrix n n ℝ,
    RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
      (A * G).trace ≤ Apos.trace) ∧
  ∃ G : Matrix n n ℝ,
    RealSymmetric G ∧ RealLoewnerBetweenZeroAndOne G ∧
      (A * G).trace = Apos.trace
def HasRealConvexDecomposition
    (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  ∀ T : Matrix d d ℝ,
    RealSymmetric T → RealLoewnerBetweenZeroAndOne T →
      ∃ (m : ℕ) (_hm : 0 < m) (p : Fin m → ℝ) (q : Fin m → d → ℝ),
        (∀ r, 0 ≤ p r) ∧
        (∑ r, p r = 1) ∧
        (∀ r, InRealUnitCube (q r)) ∧
        ∀ a b, T a b = ∑ r, p r * q r a * q r b
end OlevskiiGram


