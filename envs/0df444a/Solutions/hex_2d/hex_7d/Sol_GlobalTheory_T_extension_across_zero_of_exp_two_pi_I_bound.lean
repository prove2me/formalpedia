-- Prove2me | solution 1 for GlobalTheory.T.extension_across_zero_of_exp_two_pi_I_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T23:10:11.256879+00:00
-- url     : https://prove2.me/submissions/15f5ea43-bb41-4d59-b84a-7d12dc2adff4

import Mathlib
import Definitions.hex_44.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtensionAcrossZeroOfExpTwoPiIBound
import Mathlib
import Definitions.hex_42.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtensionAcrossZeroOfExpTwoPiIBoundStatement
import Theorems.hex_fc.hex_e9.Thm_GlobalTheory_holomorphic_extension_of_exp_two_pi_I_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Filter Topology Set
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (H : ℂ → ℂ) (r C : ℝ) (N : ℕ), 0 < r → DifferentiableOn ℂ H (Metric.ball (0 : ℂ) r \ {0}) → (∀ t ∈ Metric.ball (0 : ℂ) r, t ≠ 0 → ‖Complex.exp (2 * Real.pi * Complex.I * H t)‖ * ‖t‖ ^ N ≤ C) → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r) ∧ ∀ t ∈ Metric.ball (0 : ℂ) r, t ≠ 0 → G t = H t := by
  first | exact @GlobalTheory.holomorphic_extension_of_exp_two_pi_I_bound | exact GlobalTheory.holomorphic_extension_of_exp_two_pi_I_bound | (intros; apply GlobalTheory.holomorphic_extension_of_exp_two_pi_I_bound <;> assumption)
end _root_.GlobalTheory.T
