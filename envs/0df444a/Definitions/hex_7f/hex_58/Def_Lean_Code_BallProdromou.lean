-- Prove2me | Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
-- name    : Lean_Code_BallProdromou
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:29:43.716583+00:00
-- url     : https://prove2.me/theorems/7f58ecd0-1b4c-5a3c-9da6-3d3b2d16c389
-- title:
--   Ball Prodromou
-- statement:
--   Definitions and structural lemmas for Ball Prodromou, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
namespace OlevskiiGram
def weightedSquareSum {n : Type*} [Fintype n] (c : n → ℝ) (x : n → ℝ) : ℝ :=
  ∑ i, c i * x i ^ 2
def bpPhiWeights (s : ℕ → ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  fun i => if (i : ℕ) < m then s i - s m else 0
def dropLastConstraints {ι : Type*} {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) : ι → Fin m → ℝ :=
  fun j i => u j i.castSucc
def extendByZero {m : ℕ} (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc x 0
def HasBallProdromouDiagonalModel
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ) : Prop :=
  ∃ (m : ℕ) (u : d → Fin (m + 1) → ℝ) (s : ℕ → ℝ),
    (∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) ∧
    (∀ {i k : ℕ}, i ≤ k → s k ≤ s i) ∧
    s (m + 1) = 0 ∧
    τ = ∑ i : Fin (m + 1), s i ∧
    ∀ w : Fin (m + 1) → ℝ,
      realQuadraticForm A (fun j => realDot w (u j)) =
        ∑ i : Fin (m + 1), s i * w i ^ 2
def ambientOfEigenCoordinates
    {d : Type*} [Fintype d] {m : ℕ}
    (v : Fin (m + 1) → d → ℝ) (w : Fin (m + 1) → ℝ) : d → ℝ :=
  fun j => ∑ i, w i * v i j
def coordinateConstraintVectors
    {d : Type*} {m : ℕ}
    (v : Fin (m + 1) → d → ℝ) : d → Fin (m + 1) → ℝ :=
  fun j i => v i j
def HasPositiveEigenCoordinateData
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) → d → ℝ) (s : ℕ → ℝ),
    (∀ i k, realDot (v i) (v k) = if i = k then 1 else 0) ∧
    (∀ r j, (∑ k, A j k * v r k) = s r * v r j) ∧
    (∀ {i k : ℕ}, i ≤ k → s k ≤ s i) ∧
    s (m + 1) = 0 ∧
    τ = ∑ i : Fin (m + 1), s i
end OlevskiiGram


