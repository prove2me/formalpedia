-- Prove2me | Definitions.hex_da.hex_fb.Def_SourceProof_d4383b93b5184835b3bdcdf9
-- name    : SourceProof_d4383b93b5184835b3bdcdf9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:26.697501+00:00
-- url     : https://prove2.me/theorems/dafb2c9c-33dd-4250-be13-6ee801ad8eb9
-- title:
--   Source proof: iterated Comb weights eq zero
-- statement:
--   This module preserves the source proof of iterated Comb weights eq zero in the Convex Weights development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L32-L44

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex


theorem _root_.Prove2MeSourceProof.h_d4383b93b5184835b3bdcdf9 {cw : ℕ → ℕ → StdSimplex R ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) (k : ℕ) :
    ∀ n, ∀ m < n, (iteratedComb cw k n).weights m = 0 := by
  induction k with
  | zero => exact hcw 0
  | succ k ih =>
    intro n m hm
    have key (j : ℕ) (hj : (cw (k + 1) n).weights j ≠ 0) : (Convexity.iteratedComb cw k j).weights m = 0 :=
      ih j m (hm.trans_le (not_lt.1 fun h ↦ hj (hcw _ n j h)))
    simp only [Convexity.iteratedComb, weights_iConvexComb, Finsupp.sum_apply, Finsupp.smul_apply]
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [key j (Finsupp.mem_support_iff.1 hj), smul_zero]
open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

end Convexity


