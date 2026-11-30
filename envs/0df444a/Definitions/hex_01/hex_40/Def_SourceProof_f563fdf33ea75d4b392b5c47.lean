-- Prove2me | Definitions.hex_01.hex_40.Def_SourceProof_f563fdf33ea75d4b392b5c47
-- name    : SourceProof_f563fdf33ea75d4b392b5c47
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:29:09.466274+00:00
-- url     : https://prove2.me/theorems/0140c5dc-34e2-4dfc-8f44-225d710cff72
-- title:
--   Source proof: closed EBall add closed EBall
-- statement:
--   This module preserves the source proof of closed EBall add closed EBall in the Metric development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L38-L51

import Definitions.hex_e0.hex_73.Def_SourceProof_d06dc469bf7b2ee2da2382bf


@[expose] public section

open ENNReal NNReal

open Metric in
open scoped Pointwise in
theorem _root_.Prove2MeSourceProof.h_f563fdf33ea75d4b392b5c47 {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x y : E) (r s : ℝ≥0∞) :
    closedEBall x r + closedEBall y s = closedEBall (x + y) (r + s) := by
  by_cases h : r = ⊤ ∨ s = ⊤
  · obtain rfl | rfl := h <;> simp [_root_.Prove2MeSourceProof.h_d06dc469bf7b2ee2da2382bf]
  simp only [not_or] at h
  lift r to ℝ≥0 using h.1
  lift s to ℝ≥0 using h.2
  norm_cast
  simp_rw [Metric.closedEBall_coe]
  rw [_root_.closedBall_add_closedBall, NNReal.coe_add]
  all_goals simp


