-- Prove2me | Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
-- name    : PG246_SelbergDiagonal
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:59:49.613885+00:00
-- url     : https://prove2.me/theorems/3302c61d-0774-5862-9c90-268d6e40be78
-- title:
--   Independent and diagonal forms of the enlarged Selberg mass
-- statement:
--   The independent form drops the pairwise coprimality test on the least common multiples. The diagonal form is the single sum of the squared profile divided by the product of the totients. Both retain the original tuple support and factor $N/W$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), ArithmeticFunction/LYTransform, ForMathlib/NumberTheory and Gap246/Sieve/S1. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_bb.hex_01.Def_PG246_MassForm
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus
namespace PG246Weights
noncomputable section
def independentMass (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  (N : ℝ) / (W N : ℝ) *
    ∑ d ∈ domain k N δ θ ε, ∑ e ∈ domain k N δ θ ε,
      lambdaEps k N δ θ ε F d * lambdaEps k N δ θ ε F e /
        ∏ i, (Nat.lcm (d i) (e i) : ℝ)
def diagonalMass (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  (N : ℝ) / (W N : ℝ) *
    ∑ r ∈ domain k N δ θ ε,
      F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log (radius N δ θ))) ^ 2 /
        ∏ i, ((r i).totient : ℝ)
end
end PG246Weights


