-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.abs_adversarialPoint_at_used
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:56:22.863798+00:00
-- url     : https://prove2.me/submissions/028a3436-d3dc-458d-8e2e-0b7b9b89a8c8

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_2a.hex_63.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_adversarialPoint_at_used

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hDelta : 0 ≤ data.Delta)
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1))
    {i : ℕ} (hi : i < T) :
    |adversarialPoint data (data.sigma i)| = data.Delta := by
  rw [adversarialPoint_at_used data (fun t ht => (hsteps t ht).1) hi,
    abs_mul, abs_neg, abs_of_nonneg hDelta]
  rcases (hsteps i hi).2 with hxi | hxi <;> rw [hxi] <;> norm_num
end V7.Stage5AboveTwoLowerS5A2Envelope
