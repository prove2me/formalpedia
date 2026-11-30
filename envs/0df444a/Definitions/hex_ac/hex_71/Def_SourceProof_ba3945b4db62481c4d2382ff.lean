-- Prove2me | Definitions.hex_ac.hex_71.Def_SourceProof_ba3945b4db62481c4d2382ff
-- name    : SourceProof_ba3945b4db62481c4d2382ff
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:34:16.675247+00:00
-- url     : https://prove2.me/theorems/ac71b4e8-b2ee-5e81-a531-4cb40e60ecce
-- title:
--   Source proof: iterated Comb congr
-- statement:
--   This module preserves the source proof of iterated Comb congr in the Convex Weights development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L25-L30

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex

theorem _root_.Prove2MeSourceProof.h_ba3945b4db62481c4d2382ff {cw1 cw2 : ℕ → ℕ → StdSimplex R ℕ} {k : ℕ}
    (h : ∀ i ≤ k, cw1 i = cw2 i) :
    iteratedComb cw1 k = iteratedComb cw2 k := by
  induction k with
  | zero => simp [Convexity.iteratedComb, h]
  | succ k ih => simp [Convexity.iteratedComb, h, ih (fun i hi => h i (Nat.le_succ_of_le hi))]
open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

end Convexity


