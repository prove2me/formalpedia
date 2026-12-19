-- Prove2me | Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
-- name    : PG246_PrimePairs
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:36:26.491483+00:00
-- url     : https://prove2.me/theorems/828e66f3-5594-567f-a76c-017663fead19
-- title:
--   Short and full divisor pairs for the enlarged prime moment
-- statement:
--   For each prime shift restrict its divisor coordinate to one. Form a test weight by retaining tuples whose other coordinates have product at most $R^{1-\varepsilon}$. Pair the test with twice the full weight minus the test. Define the predicted prime contribution using the dyadic prime count divided by the totient of the common modulus for compatible pairs, and the sum of absolute counting errors.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/S2 and Sieve/Transforms/YmFromY, with a direct bilinear comparison. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_bb.hex_01.Def_PG246_MassForm
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus ArithmeticFunction.Moebius
namespace PG246Weights
noncomputable section
variable {k : ℕ}
def primeDomain (N : ℕ) (δ θ ε : ℝ) (m : Fin k) :=
  (domain k N δ θ ε).filter (fun d => d m = 1)
def shortDomain (N : ℕ) (δ θ ε : ℝ) (m : Fin k) :=
  (primeDomain N δ θ ε m).filter (fun d =>
    (∏ i, (d i : ℝ)) ≤ radius N δ θ ^ (1-ε))
def partialCoeff (N : ℕ) (δ θ : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Finset (Fin k → ℕ)) (d : Fin k → ℕ) : ℝ :=
  (∏ i, (μ (d i) : ℝ) * (d i)) * ∑ r ∈ U with (∀ i, d i ∣ r i),
      (1 / (∏ i, (Nat.totient (r i) : ℝ))) *
        F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log (radius N δ θ)))
def retained (N : ℕ) (δ θ ε : ℝ) (m : Fin k)
    (F : EuclideanSpace ℝ (Fin k) → ℝ) (d : Fin k → ℕ) : ℝ :=
  partialCoeff N δ θ F ((domain k N δ θ ε).filter (fun r =>
    (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ radius N δ θ ^ (1-ε))) d
def pairCoeff (N : ℕ) (δ θ ε : ℝ) (m : Fin k)
    (F : EuclideanSpace ℝ (Fin k) → ℝ) (d e : Fin k → ℕ) : ℝ :=
  retained N δ θ ε m F d *
    (2 * lambdaEps k N δ θ ε F e -
      if e ∈ shortDomain N δ θ ε m then retained N δ θ ε m F e else 0)
def primeHits (h : Fin k → ℕ) (N : ℕ) (v : ZMod (W N)) (m : Fin k)
    (d e : Fin k → ℕ) : ℝ :=
  ((Ioc N (2*N)).filter (fun n : ℕ => (n : ZMod (W N)) = v ∧ (n + h m).Prime ∧
    ∀ i, Nat.lcm (d i) (e i) ∣ n + h i)).card
def pairMod (N : ℕ) (d e : Fin k → ℕ) := W N * ∏ i, Nat.lcm (d i) (e i)
def expectedHits (N : ℕ) (d e : Fin k → ℕ) : ℝ := by
  classical
  exact if Pairwise (Function.onFun Nat.Coprime
    (Fin.cons (W N) (fun i ↦ Nat.lcm (d i) (e i)) : Fin (k+1) → ℕ))
    then ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) / (pairMod N d e).totient
    else 0
def primeMain (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∑ m : Fin k, ∑ d ∈ shortDomain N δ θ ε m, ∑ e ∈ primeDomain N δ θ ε m,
    pairCoeff N δ θ ε m F d e * expectedHits N d e
def primeError (h : Fin k → ℕ) (N : ℕ) (v : ZMod (W N)) (δ θ ε : ℝ) : ℝ :=
  ∑ m : Fin k, ∑ d ∈ shortDomain N δ θ ε m, ∑ e ∈ primeDomain N δ θ ε m,
    |primeHits h N v m d e - expectedHits N d e|
end
end PG246Weights


