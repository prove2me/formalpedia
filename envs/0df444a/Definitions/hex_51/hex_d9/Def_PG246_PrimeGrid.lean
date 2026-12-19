-- Prove2me | Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
-- name    : PG246_PrimeGrid
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:07:55.645681+00:00
-- url     : https://prove2.me/theorems/51d97eb8-029c-504a-977b-7f15467fbba4
-- title:
--   Prime moment without its prime count and the reciprocal totient grid
-- statement:
--   Factor out the dyadic prime count divided by $\varphi(W)$ from the retained main term. Compare the resulting form with a rectangular sum in which the two profiles share all coordinates except the distinguished one. The shared coordinates satisfy the short product cutoff. All grid indices are coprime to $W$, with no further restrictions.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/S2. Direct normalized pair and rectangular grid formulation. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus
namespace PG246Weights
noncomputable section
variable {k : ℕ}
def pairDensity (N : ℕ) (d e : Fin k → ℕ) : ℝ := by
  classical
  exact if Pairwise (Function.onFun Nat.Coprime
    (Fin.cons (W N) (fun i ↦ Nat.lcm (d i) (e i)) : Fin (k+1) → ℕ))
    then ((W N).totient:ℝ) / (pairMod N d e).totient else 0
def primeForm (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∑ m : Fin k, ∑ d ∈ shortDomain N δ θ ε m, ∑ e ∈ primeDomain N δ θ ε m,
    pairCoeff N δ θ ε m F d e * pairDensity N d e
def gridScale (N : ℕ) (δ θ : ℝ) : ℝ :=
  ((W N).totient:ℝ) / (W N:ℝ) * Real.log (radius N δ θ)
def gridAxis (N : ℕ) (δ θ ε : ℝ) :=
  (Icc 1 ⌊radius N δ θ ^ (1+ε)⌋₊).filter (fun n => n.Coprime (W N))
def gridPrime (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  let T := gridAxis N δ θ ε
  let R := radius N δ θ
  ∑ m : Fin k, ∑ r ∈ Fintype.piFinset (fun _ : Fin k => T) with
      (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ R ^ (1-ε),
    ∑ a ∈ T,
      F (WithLp.toLp 2 (fun i => Real.log (r i) / Real.log R)) *
      F (WithLp.toLp 2 (fun i => Real.log (Function.update r m a i) / Real.log R)) /
      (((a.totient:ℝ)) * ∏ i, ((r i).totient:ℝ))
end
end PG246Weights


