-- Prove2me | Definitions.hex_df.hex_14.Def_SourceProof_ece552740f3be33fc8a38d4a
-- name    : SourceProof_ece552740f3be33fc8a38d4a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:17:08.132151+00:00
-- url     : https://prove2.me/theorems/df140704-af82-4b56-bb90-ddc150309439
-- title:
--   Source proof: e Lp Norm weights sum le
-- statement:
--   This module preserves the source proof of e Lp Norm weights sum le in the Convex Weights development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L65-L80

import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Definitions.hex_4a.hex_84.Def_SourceProof_7b053825c4e3e5e1e4b4d5b2


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem _root_.Prove2MeSourceProof.h_ece552740f3be33fc8a38d4a {μ : Measure Ω} (w : StdSimplex ℝ ℕ)
    {h : ℕ → Ω → E} {B : ℝ≥0∞}
    (hB : ∀ m, sourceELpNorm (h m) 1 μ ≤ B) :
    sourceELpNorm (w.weights.sum fun m c ↦ c • h m) 1 μ ≤ B := by
  classical
  by_cases htop : B = ∞
  · simp [htop]
  have hm (m : ℕ) : AEStronglyMeasurable (h m) μ := by
    by_contra hn
    have hle := hB m
    simp [Convexity.sourceELpNorm, hn, htop] at hle
  have hb (m : ℕ) : eLpNorm (h m) 1 μ ≤ B := by
    simpa only [_root_.Prove2MeSourceProof.h_7b053825c4e3e5e1e4b4d5b2 (hm m)] using hB m
  have hs : AEStronglyMeasurable (w.weights.sum fun m c ↦ c • h m) μ := by
    rw [Finsupp.sum]
    exact Finset.aestronglyMeasurable_sum _ (fun m _ ↦ (hm m).const_smul _)
  rw [_root_.Prove2MeSourceProof.h_7b053825c4e3e5e1e4b4d5b2 hs, Finsupp.sum]
  calc eLpNorm (∑ m ∈ w.weights.support, w.weights m • h m) 1 μ
      ≤ ∑ m ∈ w.weights.support, eLpNorm (w.weights m • h m) 1 μ :=
        eLpNorm_sum_le (fun m _ ↦ (hm m).const_smul _) le_rfl
    _ ≤ ∑ m ∈ w.weights.support, ENNReal.ofReal (w.weights m) * B :=
        Finset.sum_le_sum fun m _ ↦ by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (w.nonneg m)]
          exact mul_le_mul_right (hb m) _
    _ = B := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ w.nonneg m,
          show ∑ m ∈ w.weights.support, w.weights m = 1 from w.total, ENNReal.ofReal_one,
          one_mul]
end Convexity


