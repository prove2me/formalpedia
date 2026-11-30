-- Prove2me | Definitions.hex_6a.hex_14.Def_SourceProof_82d03b7d8e7ead6a272964d8
-- name    : SourceProof_82d03b7d8e7ead6a272964d8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:32:25.527089+00:00
-- url     : https://prove2.me/theorems/6a144286-9d75-5f8b-a4a7-9aacbbbe5631
-- title:
--   BrownianMotion source proof in ENNReal
-- statement:
--   BrownianMotion source proof in ENNReal. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L49-L50

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

namespace ENNReal

protected theorem _root_.Prove2MeSourceProof.h_82d03b7d8e7ead6a272964d8 (a b : ℝ≥0∞) (n : ℕ) : (a / b) ^ n = a ^ n / b ^ n := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
end ENNReal


