-- Prove2me | Definitions.hex_3e.hex_ba.Def_Prove2MeZhuJacobiStirling
-- name    : Prove2MeZhuJacobiStirling
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:49.527113+00:00
-- url     : https://prove2.me/theorems/3ebad567-b449-5fb3-899a-48d3101239cf
-- title:
--   A negative Hankel coefficient for Zhu’s Jacobi–Stirling polynomials — definitions
-- statement:
--   The recurrence has row zero equal to one in column zero and zero elsewhere. Each positive-row entry equals the previous row’s preceding entry plus the staying entry with weight ak²+bk. The row polynomial is the ordinary unweighted generating polynomial. Each selected minor uses the sum of its two indices. The property asks for every coefficient of every minor with increasing row and column indices to be nonnegative.
-- source:
--   Bao-Xuan Zhu, Coefficientwise Hankel-total positivity, §5.2 immediately after (5.10), DOI 10.1016/j.aim.2024.109695, https://arxiv.org/pdf/2202.03793#page=24

import Mathlib

namespace Prove2MeZhuJacobiStirling

open scoped BigOperators

def entry {R : Type*} [CommRing R] (a b : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => entry a b n k +
      (a*((k+1 : ℕ) : R)^2+b*((k+1 : ℕ) : R))*entry a b n (k+1)

def row {R : Type*} [CommRing R] (a b x : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n+1), entry a b n k*x^k

abbrev Poly := MvPolynomial (Fin 3) ℤ

noncomputable def minor {n : ℕ} (I J : Fin n → ℕ) : Poly :=
  (Matrix.of fun i j =>
    row (MvPolynomial.X 0 : Poly) (MvPolynomial.X 1) (MvPolynomial.X 2) (I i+J j)).det

def CoefficientwisePositive : Prop :=
  ∀ (n : ℕ) (I J : Fin n → ℕ), StrictMono I → StrictMono J →
    ∀ d, 0 ≤ (minor I J).coeff d

end Prove2MeZhuJacobiStirling


