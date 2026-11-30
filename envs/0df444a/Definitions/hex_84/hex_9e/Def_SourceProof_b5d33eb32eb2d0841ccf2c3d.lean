-- Prove2me | Definitions.hex_84.hex_9e.Def_SourceProof_b5d33eb32eb2d0841ccf2c3d
-- name    : SourceProof_b5d33eb32eb2d0841ccf2c3d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:28.283859+00:00
-- url     : https://prove2.me/theorems/849e074d-4eef-4c9a-a8d1-3f22bec69742
-- title:
--   BrownianMotion source proof in ENNReal
-- statement:
--   BrownianMotion source proof in ENNReal. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L11-L12

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

namespace ENNReal

protected theorem _root_.Prove2MeSourceProof.h_b5d33eb32eb2d0841ccf2c3d (n : ℕ) : ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i ≤ 2 :=
  (ENNReal.sum_le_tsum (s := Finset.range n)).trans_eq ENNReal.tsum_geometric_two
end ENNReal


