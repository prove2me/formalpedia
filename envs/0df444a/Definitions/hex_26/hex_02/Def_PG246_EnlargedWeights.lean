-- Prove2me | Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
-- name    : PG246_EnlargedWeights
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:43:33.44079+00:00
-- url     : https://prove2.me/theorems/2602bff8-b980-5703-98e1-21de81042ef7
-- title:
--   Enlarged Selberg weights and common moment scale for DHL(50, 2)
-- statement:
--   Define the common scale and the Möbius-weighted coefficients over squarefree tuples coprime to the primorial. The support cutoff is enlarged to R^(1+ε) while the logarithmic coordinates still use log R.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/Weight and Sieve/Common/S2mEvalAssembly. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Mathlib
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license. Authors: Axiom Math
Adapted to standalone definitions for the two enlarged sieve estimates.
-/
open scoped ArithmeticFunction.Moebius
open Finset PrimeGaps
namespace PG246Weights
noncomputable section
def radius (N : ℕ) (δ θ : ℝ) : ℝ := (N : ℝ) ^ (θ / 2 - δ)
def scale (k N : ℕ) (δ θ : ℝ) : ℝ :=
  ((sieveModulus N).totient : ℝ) ^ k * (N : ℝ) * Real.log (radius N δ θ) ^ k /
    (sieveModulus N : ℝ) ^ (k + 1)
def tuples (k R modN : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact {d ∈ {r ∈ Fintype.piFinset fun _ : Fin k ↦ Icc 1 R | ∏ i, r i ≤ R} |
    (∏ i, d i).Coprime modN ∧ Squarefree (∏ i, d i)}
def lambdaEps (k N : ℕ) (δ θ ε : ℝ)
    (F : EuclideanSpace ℝ (Fin k) → ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, (μ (d i) : ℝ) * (d i)) * ∑ r ∈ tuples k
      ⌊(radius N δ θ) ^ (1 + ε)⌋₊ (PrimeGaps.sieveModulus N)
      with (∀ i, d i ∣ r i),
      (1 / (∏ i, (Nat.totient (r i) : ℝ))) *
        F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log (radius N δ θ)))

end
end PG246Weights


