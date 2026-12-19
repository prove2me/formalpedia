-- Prove2me | Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
-- name    : PG246_PrimeKernel
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:35:37.714134+00:00
-- url     : https://prove2.me/theorems/44f380fe-2023-5e81-b08e-6325ce6bb0f9
-- title:
--   Local prime kernels for the retained moment
-- statement:
--   Label each prime by the coordinate it divides in a squarefree tuple, or leave it unassigned. Remove the distinguished prime coordinate before applying the local Möbius expansion, retaining both original reciprocal totient factors. The profile form sums products of these kernels with the retained and complementary profile weights.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/Weight and Sieve/S2m, with a direct prime-by-prime expansion. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus
namespace PG246Weights
noncomputable section
variable {k : ℕ}
def primeSet (N : ℕ) (δ θ ε : ℝ) :=
  (gridAxis N δ θ ε).filter Nat.Prime
def shade (d : Fin k → ℕ) (p : ℕ) : Option (Fin k) := by
  classical
  exact if h : ∃ i, p ∣ d i then some h.choose else none
def localPhi (p : ℝ) (x : Option (Fin k)) := if x = none then (1:ℝ) else p-1
def stripM (m : Fin k) (x : Option (Fin k)) := if x = some m then none else x
def rawKernel (p : ℝ) : Option (Fin k) → Option (Fin k) → ℝ
  | none,none => 1
  | some i,some j => 1 - 2*p/(p-1) + (if i=j then p*p/(p-1) else 0)
  | _,_ => 1 - p/(p-1)
def primeKernel (m : Fin k) (p : ℝ) (x y : Option (Fin k)) :=
  rawKernel p (stripM m x) (stripM m y) / (localPhi p x * localPhi p y)
def shortTest (N : ℕ) (δ θ ε : ℝ) (m : Fin k) (r : Fin k → ℕ) : Prop :=
  (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ radius N δ θ ^ (1-ε)
def profileVal (N : ℕ) (δ θ : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) (r : Fin k → ℕ) :=
  F (WithLp.toLp 2 (fun i => Real.log (r i) / Real.log (radius N δ θ)))
def pairProfile (N : ℕ) (δ θ ε : ℝ) (m : Fin k) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (r s : Fin k → ℕ) : ℝ := by
  classical
  exact if shortTest N δ θ ε m r then
    profileVal N δ θ F r * ((if shortTest N δ θ ε m s then 1 else 2) * profileVal N δ θ F s)
    else 0
def profileForm (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (K : Fin k → ℝ → Option (Fin k) → Option (Fin k) → ℝ) :=
  let P := primeSet N δ θ ε
  let D := domain k N δ θ ε
  ∑ m : Fin k, ∑ r ∈ D, ∑ s ∈ D, pairProfile N δ θ ε m F r s *
    ∏ p : P, K m p.val (shade r p.val) (shade s p.val)
end
end PG246Weights


