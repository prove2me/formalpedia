-- Prove2me | Definitions.hex_95.hex_5b.Def_SourceProof_a2d1263065e6b93abd972bc4
-- name    : SourceProof_a2d1263065e6b93abd972bc4
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:36:32.232665+00:00
-- url     : https://prove2.me/theorems/955bfed9-b158-4a4c-8890-93935eb43b2d
-- title:
--   BrownianMotion source proof in MeanInequalities
-- statement:
--   BrownianMotion source proof in MeanInequalities. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L46-L52

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities


@[expose] public section

open MeasureTheory ENNReal

namespace ENNReal

theorem _root_.Prove2MeSourceProof.h_a2d1263065e6b93abd972bc4 {p : ℝ} {ι : Type*} {I : Finset ι} {f : ι → ℝ≥0∞}
    (hp : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ I, f i) ^ p ≤ ∑ i ∈ I, f i ^ p := by
  classical
  induction I using Finset.induction with
  | empty => simpa using by bound
  | insert i I hi ih => simpa [Finset.sum_insert hi] using
      (ENNReal.rpow_add_le_add_rpow _ _ (le_of_lt hp) hp1).trans (by gcongr)
end ENNReal


