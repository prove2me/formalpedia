-- Prove2me | Definitions.hex_c7.hex_52.Def_FbddLow_BinaryPolynomial
-- name    : FbddLow_BinaryPolynomial
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T04:57:50.074433+00:00
-- url     : https://prove2.me/theorems/c752a57e-db11-5ef8-997b-367503e48990
-- title:
--   Multivariate cost expressions for the bit-stream algorithm
-- statement:
--   `CostPoly` is a multivariate polynomial over natural-number coefficients in five variables, with `costVar` selecting a variable. The definitions `cellCostPoly`, `buildCostPoly`, `preparedCostPoly`, and `boundedCostPoly` compose arithmetic expressions for the corresponding cell, table-building, prepared-query, and bounded-search costs; `algorithmCostPoly` and `encodedAlgorithmCostPoly` combine these expressions for the algorithm and its encoded-input wrapper. These are cost polynomials, not proof statements that a standard machine runs within those costs.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_8d.hex_0a.Def_FbddLow_BinaryGraph
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace FbddLow.BinaryStorage

noncomputable section

open MvPolynomial

abbrev CostPoly := MvPolynomial (Fin 5) ℕ

def costVar (i : Fin 5) : CostPoly := X i

def cellCostPoly (n s d p : CostPoly) : CostPoly :=
  let u := n + s + d + p + 10
  2 * (u + 1) + 3 * (6 * u + 9) +
    ((n + 1) * (40 * (p + n) + 50) + 48 * (2 * p + n + 4) + 8) +
    4 * (2 * p + n + 5) * (p + 1) + 10

def diffCostPoly (n s m d p : CostPoly) : CostPoly := 8 * (n + s + m + d + p + 10)

def buildCostPoly (n s m d p : CostPoly) : CostPoly :=
  (s * ((d + 1) * (p + 1) + 1) +
    s * (s * ((d + 1) * (p * (cellCostPoly n s d p + 1) + 1) + 1) + 1)) +
  (m * ((d + 1) * (p + 1) + 1) +
    m * (m * ((d + 1) * (p * (cellCostPoly n m d p + 1) + 1) + 1) + 1)) +
  (p * (diffCostPoly n s m d p + 1) + 1) + 1

def preparedCostPoly (n s m d p : CostPoly) : CostPoly :=
  ((d + 2) ^ 4 + 2 * (d + 1) + 1) + (p + 1) ^ 4 +
  ((p + 1) + (p + 1) * (p + 2) + 1) + s + m + (d + 1) +
  buildCostPoly n s m d p + 1

def boundedCostPoly (n s m d S : CostPoly) : CostPoly :=
  let cap := 4 * (n * (S * S) + 1)
  (cap + 1) ^ 2 + cap * (preparedCostPoly n s m d cap + cap + 3) + 2

def algorithmCostPoly : CostPoly :=
  let n := costVar 0
  let s := costVar 1
  let m := costVar 2
  let d := costVar 3
  let S := costVar 4
  let B := boundedCostPoly n s m d S
  (n + 1) + ((d + 2) ^ 2 + (d + 1) * (B + 1) + 2) +
  (n + 1) ^ 2 + (n * (B + 3 * n + 7) + 1) + 2 * n + 1

def costValues (n s m d S : ℕ) : Fin 5 → ℕ := ![n, s, m, d, S]



def encodedAlgorithmCostPoly : CostPoly :=
  let n := costVar 0
  let s := costVar 1
  let m := costVar 2
  s * (n + 2 * s + 2) + m * (n + 2 * m + 2) + s + m + algorithmCostPoly + 1









end

end FbddLow.BinaryStorage


