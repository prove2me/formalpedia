-- Prove2me | Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
-- name    : GleasonFinite_Gleason_ProjectionPackage
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:16:31.549656+00:00
-- url     : https://prove2.me/theorems/3ce6e477-dcc6-49f4-a576-1cb36faf8ccc
-- title:
--   Projection Package
-- statement:
--   Definitions and structural lemmas for Projection Package, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace Gleason
section Gram
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}
def colMatrix (e : Fin k → EuclideanSpace 𝕜 (Fin N)) : Matrix (Fin N) (Fin k) 𝕜 :=
  Matrix.of fun a i => e i a
end Gram
variable {N : ℕ}
def rankOne (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  vecMulVec (⇑v) (star ⇑v)
def IsFrameFunction (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (f : EuclideanSpace 𝕜 (Fin n) → ℝ)
    (W : ℝ) : Prop :=
  ∀ b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)), ∑ i, f (b i) = W
structure ProjectionPackage (N : ℕ) where
  /-- The assignment. -/
  p : Matrix (Fin N) (Fin N) ℂ → ℝ
  /-- `0 ≤ p P` for every projection. -/
  nonneg : ∀ P, IsStarProjection P → 0 ≤ p P
  /-- `p 1 = 1`. -/
  total_one : p 1 = 1
  /-- `p (P + Q) = p P + p Q` for orthogonal projections (`P * Q = 0`). -/
  additive : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q
namespace ProjectionPackage
variable (OP : ProjectionPackage N)
def frame (v : EuclideanSpace ℂ (Fin N)) : ℝ := OP.p (rankOne v)
def realCombination {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℂ (Fin N) :=
  ∑ i, ((x i : ℝ) : ℂ) • e i
def realRestrict {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin k)) :
    ℝ :=
  OP.frame (realCombination e x)
end ProjectionPackage
end Gleason
end


