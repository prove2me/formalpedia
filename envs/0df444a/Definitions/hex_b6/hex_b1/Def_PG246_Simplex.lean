-- Prove2me | Definitions.hex_b6.hex_b1.Def_PG246_Simplex
-- name    : PG246_Simplex
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:17:37.859627+00:00
-- url     : https://prove2.me/theorems/b6b16a6f-23f2-5b6f-a377-0b078f217456
-- title:
--   Simplex domains and squared marginals for the prime gaps sieve
-- statement:
--   The enlarged simplex consists of nonnegative vectors with coordinate sum at most $1+\varepsilon$. The shrunken slice has one fewer coordinate and sum at most $1-\varepsilon$. The functional $J$ integrates the square of a coordinate marginal over the slice.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Analysis/Simplex.lean and Gap246/Variational/{EnlargedSimplex,Marginal}.lean, selected definitions.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/- Adapted definitions from Axiom Math, PrimeGapsLib (Apache 2.0). -/
open EuclideanSpace Finset Metric

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

namespace EuclideanSpace

/-- The set of nonnegative vectors whose coordinate sum is at most `s`. -/

def scaledStdSimplex (k : ℕ) (s : ℝ) : Set ES(ℝ, k) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s}

/-- The notation `𝓡(k, s)` denotes the scaled standard simplex `scaledStdSimplex k s`. -/

scoped[PrimeGaps] notation "𝓡(" k ", " s ")" => scaledStdSimplex k s

/-- The notation `𝓡 k` denotes the standard simplex `scaledStdSimplex k 1`. -/

scoped[PrimeGaps] notation "𝓡" k:max => scaledStdSimplex k 1

open scoped PrimeGaps

@[simp]
theorem mem_scaledStdSimplex_iff {k : ℕ} {s : ℝ} {x : ES(ℝ, k)} :
    x ∈ 𝓡(k, s) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s := Set.mem_ofPred


end EuclideanSpace
open MeasureTheory
open EuclideanSpace
open scoped PrimeGaps

namespace Gaps246

/-- **`def_enl`.** The ε-enlarged simplex `𝒯_ε ⊆ ES(ℝ, k)`: the corner region with
the total-mass bound relaxed from `1` to `1 + ε`.  At `ε = 0` this is `𝓡 k`. -/
def enlargedSimplex (k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin k)) := 𝓡(k, 1 + ε)

/-- **`def_shr`.** The ε-shrunken `(k-1)`-slice `𝒮_ε ⊆ ES(ℝ, k-1)`: the corner region
with the total-mass bound tightened from `1` to `1 - ε`.  At `ε = 0` this is `𝓡 (k-1)`. -/
def shrunkenSlice (k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (k - 1))) := 𝓡(k - 1, 1 - ε)

noncomputable def sliceInsert (k : ℕ) (i : Fin k) (s : ℝ) (t : Fin (k - 1) → ℝ) : Fin k → ℝ :=
  fun j ↦
    if h : (j : ℕ) < (i : ℕ) then t ⟨j, by have := i.2; omega⟩
    else if h2 : (j : ℕ) = (i : ℕ) then s
    else t ⟨(j : ℕ) - 1, by have := j.2; omega⟩
noncomputable def jEps (k : ℕ) (ε : ℝ) (i : Fin k) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∫ t in shrunkenSlice k ε, (∫ s in Set.Ici (0 : ℝ), F (WithLp.toLp 2 (sliceInsert k i s t))) ^ 2
end Gaps246


