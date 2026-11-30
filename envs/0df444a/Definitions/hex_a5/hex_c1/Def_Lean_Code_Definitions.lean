-- Prove2me | Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
-- name    : Lean_Code_Definitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:13:57.541137+00:00
-- url     : https://prove2.me/theorems/a5c139ab-43b6-58cf-b7f1-b0472e6d5e58
-- title:
--   Definitions
-- statement:
--   Definitions and structural lemmas for Definitions, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/Definitions.lean

import Definitions.hex_7c.hex_bd.Def_Lean_Code_FiniteAPI
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace OlevskiiGram
def realDot {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * y i
def realQuadraticForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, A i j * x j
def RealSymmetric {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, A i j = A j i
def RealPSD {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ realQuadraticForm A x
def RealLoewnerLE {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Prop :=
  RealPSD (B - A)
def RealLoewnerBetweenZeroAndOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop :=
  RealPSD A ∧ RealLoewnerLE A 1
def InRealUnitCube {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i, |x i| ≤ 1
def realRankOne {ι : Type*} (q : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => q i * q j
def ComplexHermitian {ι : Type*} (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, A j i = star (A i j)
def complexReMatrix {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => (A i j).re
def complexImMatrix {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => (A i j).im
def complexQuadraticFormRe {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  Complex.re (∑ i, star (x i) * ∑ j, A i j * x j)
def ComplexPSD {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  ∀ x : ι → ℂ, 0 ≤ complexQuadraticFormRe A x
def ComplexLoewnerBetweenZeroAndOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Prop :=
  ComplexPSD A ∧ ComplexPSD (1 - A)
def realBlockMatrix {ι : Type*} (A B : Matrix ι ι ℝ) :
    Matrix (Sum ι ι) (Sum ι ι) ℝ
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inl i, Sum.inr j => -B i j
  | Sum.inr i, Sum.inl j => B i j
  | Sum.inr i, Sum.inr j => A i j
end OlevskiiGram


