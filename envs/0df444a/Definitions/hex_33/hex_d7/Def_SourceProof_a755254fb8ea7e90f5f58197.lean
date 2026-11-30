-- Prove2me | Definitions.hex_33.hex_d7.Def_SourceProof_a755254fb8ea7e90f5f58197
-- name    : SourceProof_a755254fb8ea7e90f5f58197
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:04.779136+00:00
-- url     : https://prove2.me/theorems/33d77624-6b78-4249-be58-fb2d4227f584
-- title:
--   Source proof: i Convex Comb sum smul
-- statement:
--   This module preserves the source proof of i Convex Comb sum smul in the Convex Weights development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L46-L58

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex

theorem _root_.Prove2MeSourceProof.h_a755254fb8ea7e90f5f58197 {E : Type*} (a : StdSimplex R M) (b : M → StdSimplex R N) (f : N → E)
    [AddCommGroup E] [Module R E] [IsDomain R] :
    (iConvexComb a b).weights.sum (fun m cwm ↦ cwm • f m) =
  a.weights.sum (fun i wi ↦ wi • (b i).weights.sum (fun m bm ↦ bm • f m)) := by
  classical
  simp only [iConvexComb, weights_sConvexComb, weights_map]
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul]),
      Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun d r₁ r₂ => by simp [add_smul, Finsupp.sum_add_index, add_smul])]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finsupp.support_smul_eq (by grind)]
  simp [Finset.smul_sum, Finsupp.smul_apply, smul_smul]
open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

end Convexity


