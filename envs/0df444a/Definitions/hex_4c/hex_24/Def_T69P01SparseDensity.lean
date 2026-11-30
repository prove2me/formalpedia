-- Prove2me | Definitions.hex_4c.hex_24.Def_T69P01SparseDensity
-- name    : T69P01SparseDensity
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:35:35.301583+00:00
-- url     : https://prove2.me/theorems/4c247af7-a9ae-5d2b-a260-3226acc34b02
-- title:
--   Cumulative sparse-density model and comparison scale
-- statement:
--   Defines the real level ceiling 2^(m^β), integer-valued feasible layer counts with capacity 2^m and the pointwise ceiling, the partial ceiling and count sums through level n, and the scale n^(1−β)2^(n^β). SharpCumulativeDensity includes the direct series upper bound, the uniform upper bound for all admissible integer count sequences, and a lower-bound witness sequence of actual integer counts.
-- source:
--   P01 candidate event P01:282; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace CumulativeSparseDensitySharp

/-- The real-valued pointwise density ceiling at level `m`. -/
def LevelCeiling (β : ℝ) (m : ℕ) : ℝ :=
  Real.rpow 2 ((m : ℝ) ^ β)

/-- An integer-valued sequence of layer counts obeys the density ceiling. -/
def DensityAdmissible (β : ℝ) (count : ℕ → ℕ) : Prop :=
  ∀ m, (count m : ℝ) ≤ LevelCeiling β m

/-- Number of available binary strings at level `m`. -/
def LayerCapacity (count : ℕ → ℕ) : Prop :=
  ∀ m, count m ≤ 2 ^ m
/-- The partial sum of the real exponential terms through level `n`. -/
def CeilingSum (β : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), LevelCeiling β m

/-- Cumulative count through level `n`, including level zero. -/
def CumulativeCount (count : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (count m : ℝ)

/-- The comparison scale in the sharp cumulative-density estimate. -/
def SharpScale (β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 - β) * Real.rpow 2 ((n : ℝ) ^ β)

/-- Uniform upper bound for the ceiling series and every integer layer-count
sequence satisfying the pointwise density ceiling, together with a realizable
integer sequence attaining that order of growth. Constants and thresholds may
depend on `β`. -/
def SharpCumulativeDensity (β : ℝ) : Prop :=
  (∃ C N : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    CeilingSum β n ≤ C * SharpScale β n) ∧
  (∃ C N : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ count : ℕ → ℕ,
    DensityAdmissible β count → LayerCapacity count →
      CumulativeCount count n ≤ C * SharpScale β n) ∧
  (∃ c N : ℝ, 0 < c ∧ ∃ count : ℕ → ℕ,
    DensityAdmissible β count ∧ LayerCapacity count ∧
      ∀ n : ℕ, N ≤ n → c * SharpScale β n ≤ CumulativeCount count n)



end CumulativeSparseDensitySharp


