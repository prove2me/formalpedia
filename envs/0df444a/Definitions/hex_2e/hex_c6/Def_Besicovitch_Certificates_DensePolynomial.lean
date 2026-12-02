-- Prove2me | Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
-- name    : Besicovitch_Certificates_DensePolynomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:54:21.452905+00:00
-- url     : https://prove2.me/theorems/2ec681aa-6fd4-574c-b788-6fbc18aefa0e
-- title:
--   Dense Polynomial
-- statement:
--   Definitions and structural lemmas for Dense Polynomial, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
set_option autoImplicit false
@[expose] public section
@[expose] public section
namespace Besicovitch
abbrev DenseUnivariate := List ℚ
namespace DenseUnivariate
def add : DenseUnivariate → DenseUnivariate → DenseUnivariate
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q
def scale (a : ℚ) (p : DenseUnivariate) : DenseUnivariate :=
  p.map (a * ·)
def neg (p : DenseUnivariate) : DenseUnivariate :=
  p.map (-·)
def mul : DenseUnivariate → DenseUnivariate → DenseUnivariate
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)
noncomputable def eval : DenseUnivariate → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * eval p x
def coefficientL1Norm (p : DenseUnivariate) : ℚ :=
  (p.map abs).sum
def deriv : DenseUnivariate → DenseUnivariate
  | [] => []
  | _ :: p => add p (0 :: deriv p)
end DenseUnivariate
abbrev DenseBivariatePolynomial := List DenseUnivariate
namespace DenseBivariatePolynomial
def add : DenseBivariatePolynomial → DenseBivariatePolynomial → DenseBivariatePolynomial
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => DenseUnivariate.add a b :: add p q
def scale (a : ℚ) (p : DenseBivariatePolynomial) : DenseBivariatePolynomial :=
  p.map (DenseUnivariate.scale a)
def neg (p : DenseBivariatePolynomial) : DenseBivariatePolynomial :=
  p.map DenseUnivariate.neg
def scaleRow (a : DenseUnivariate) (p : DenseBivariatePolynomial) : DenseBivariatePolynomial :=
  p.map (DenseUnivariate.mul a)
def mul : DenseBivariatePolynomial → DenseBivariatePolynomial → DenseBivariatePolynomial
  | [], _ => []
  | a :: p, q => add (scaleRow a q) ([] :: mul p q)
def constant (a : ℚ) : DenseBivariatePolynomial := [[a]]
def first : DenseBivariatePolynomial := [[0], [1]]
def second : DenseBivariatePolynomial := [[0, 1]]
def pow (p : DenseBivariatePolynomial) : ℕ → DenseBivariatePolynomial
  | 0 => constant 1
  | n + 1 => mul (pow p n) p
noncomputable def eval : DenseBivariatePolynomial → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, x, y => DenseUnivariate.eval a y + x * eval p x y
def coefficientL1Norm (p : DenseBivariatePolynomial) : ℚ :=
  (p.map DenseUnivariate.coefficientL1Norm).sum
def derivFirst : DenseBivariatePolynomial → DenseBivariatePolynomial
  | [] => []
  | _ :: p => add p ([] :: derivFirst p)
def derivSecond (p : DenseBivariatePolynomial) : DenseBivariatePolynomial :=
  p.map DenseUnivariate.deriv
end DenseBivariatePolynomial
end Besicovitch


