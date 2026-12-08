-- Prove2me | Definitions.hex_74.hex_df.Def_FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_PairingUnique
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_PairingUnique
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:20.833927+00:00
-- url     : https://prove2.me/theorems/74dfcd06-499f-52b9-92dd-9df326b59841
-- title:
--   Uniqueness of quadratic pairing polynomials
-- statement:
--   A statement that any real polynomial giving a bijection from pairs of naturals to naturals is one of the two Cantor pairing polynomials.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:23

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

def PairingUnique : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1


