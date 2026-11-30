-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.flat_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:40.633323+00:00
-- url     : https://prove2.me/submissions/56e219c4-354d-4298-983e-0a309d8cabc6

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection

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
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (n : ℤ) (P : Pt E g) :
    flat τ (mulN n P) = (n : ℝ) • flat τ P := by
  ext (i | i) <;>
    simp [flat, flatOf, mulN, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_sub, mul_assoc]
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
