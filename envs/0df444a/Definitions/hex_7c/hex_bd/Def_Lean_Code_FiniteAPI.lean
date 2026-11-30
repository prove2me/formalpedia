-- Prove2me | Definitions.hex_7c.hex_bd.Def_Lean_Code_FiniteAPI
-- name    : Lean_Code_FiniteAPI
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:06:08.438442+00:00
-- url     : https://prove2.me/theorems/7cbdb7b3-ecd2-5fe6-bf18-a2e6d438d17a
-- title:
--   Finite API
-- statement:
--   Definitions and structural lemmas for Finite API, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/FiniteAPI.lean

import Mathlib
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace OlevskiiGram
abbrev μ01 : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)
def gramMatrix {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : Fin N → H) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k => inner ℂ (z k) (z j)
def matrixL2Operator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin N) (n := Fin N)) A)
def matrixL2OperatorNormLE {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (C : ℝ) : Prop :=
  ‖matrixL2Operator A‖ ≤ C
def LInfNormLe (C : ℝ) (f : ℝ → ℂ) : Prop :=
  eLpNormEssSup f μ01 ≤ ENNReal.ofReal C
def RepresentsGramMatrixWithBound {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : ℝ) (z : Fin N → H) (f : Fin N → ℝ → ℂ) : Prop :=
  (∀ j, LInfNormLe C (f j)) ∧
    ∀ j k,
      (∫ t in Set.Ioo (0 : ℝ) (1 : ℝ), (f j) t * star ((f k) t)) =
        inner ℂ (z k) (z j)
end OlevskiiGram


