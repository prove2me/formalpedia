-- Prove2me | Definitions.hex_bb.hex_01.Def_PG246_MassForm
-- name    : PG246_MassForm
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:48:15.233982+00:00
-- url     : https://prove2.me/theorems/bb01e3d0-1c89-5c2b-8dad-fe1b66a2dd4f
-- title:
--   Chinese remainder main term for the enlarged Selberg mass
-- statement:
--   For each pair of supported tuples use $N/(W\prod_i[d_i,e_i])$ when all moduli are pairwise coprime and zero otherwise. Sum against the two Selberg coefficients to define the main term. Also record the sum of absolute coefficients.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/CRT, Sieve/S1/CRT and Gap246/Sieve/Weight. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights

open Finset PrimeGaps
open scoped PrimeGaps.sieveModulus
namespace PG246Weights
noncomputable section
def domain (k N : ℕ) (δ θ ε : ℝ) :=
  tuples k ⌊(radius N δ θ) ^ (1 + ε)⌋₊ (W N)
def density {k : ℕ} (N : ℕ) (d e : Fin k → ℕ) : ℝ := by
  classical
  exact if Pairwise (Function.onFun Nat.Coprime
    (Fin.cons (W N) (fun i ↦ Nat.lcm (d i) (e i)) : Fin (k+1) → ℕ))
    then (N : ℝ) / ((W N * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0
def massMain (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∑ d ∈ domain k N δ θ ε, ∑ e ∈ domain k N δ θ ε,
    lambdaEps k N δ θ ε F d * lambdaEps k N δ θ ε F e * density N d e
def coeffNorm (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∑ d ∈ domain k N δ θ ε, |lambdaEps k N δ θ ε F d|
end
end PG246Weights


