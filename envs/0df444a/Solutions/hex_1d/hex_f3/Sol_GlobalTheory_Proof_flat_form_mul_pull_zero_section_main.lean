-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:21:19.179925+00:00
-- url     : https://prove2.me/submissions/31760135-e1b1-425e-a736-568d9ca81f61

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_zeroSec_part
import Theorems.hex_77.hex_57.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_mulN_part

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.Proof.flat_form_mul_pull_zero_section
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → (∀ n : ℤ, ∀ P ∈ cov B g, pull (mulN n) (om0 τ) P = ((n : ℝ) ^ 2) • om0 τ P) ∧ (∀ b ∈ B, (om0 τ (zeroSec g b)).compContinuousLinearMap (fderiv ℝ (zeroSec g) b) = 0) := by
  intro g E _ _ _ B τ _
  exact ⟨fun n P _ => mulN_part τ n P, fun b _ => zeroSec_part τ b⟩
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
