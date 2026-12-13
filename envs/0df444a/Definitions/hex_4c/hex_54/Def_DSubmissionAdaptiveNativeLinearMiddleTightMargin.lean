-- Prove2me | Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin
-- name    : DSubmissionAdaptiveNativeLinearMiddleTightMargin
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:18:01.4497+00:00
-- url     : https://prove2.me/theorems/4c5466d7-ff49-5c51-ab6c-8e39e7c39f47
-- title:
--   D module Submission.AdaptiveNative.LinearMiddleTightMargin
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! The repair-free recurrence with a strict rational margin for the
local coefficient 6717/1000. The setup and axis ledger use the same
budgets as closeLinearMiddle. -/

namespace AdaptiveDFT.AdaptiveWalshRecurrence
open scoped BigOperators
open Finset Filter

theorem tightLinearMiddle_margin :
    (39/32 : ℝ) + (6717/1000) * Real.sqrt (67/100) < 6717/1000 := by
  have hs : Real.sqrt (67/100 : ℝ) < (818536/1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem closeLinearMiddleTight
    (cost : ℕ → ℝ) (countAxis : ℕ → ℕ) (axis : ℕ → ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (hledger : ∀ᶠ k in atTop,
      cost k ≤ squareRootEnvelope (5/8) k +
        ∑ i ∈ range (countAxis k), weight k i * cost (axis k i) ∧
      (∀ i ∈ range (countAxis k), 0 ≤ weight k i ∧ axis k i < k ∧
        logWidth (axis k i) ≤ (67/100) * logWidth k) ∧
      (∑ i ∈ range (countAxis k), weight k i) ≤ squareRootEnvelope (39/32) k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, cost k ≤ M * squareRootEnvelope (6717/1000) k :=
  closeRepairFree cost countAxis axis weight (67/100) (5/8) (39/32) (6717/1000)
    (by norm_num) (by norm_num) (by norm_num) tightLinearMiddle_margin hledger

end AdaptiveDFT.AdaptiveWalshRecurrence


