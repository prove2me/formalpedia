-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SectionNormLog_proof_f04c07fbb9be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:26:07.536672+00:00
-- url     : https://prove2.me/submissions/864a0f7b-05c4-4f51-a84a-64c4679c9e33

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1f.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSectionNormLog
import Theorems.hex_26.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_sq_line_b4baa952f847

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SectionNormLog
theorem _root_.solution (h0 : BlochOverlap.Statement) : SectionNormLog.Statement := by
  intro e₁ e₂ h₁ h₂
  have hsq := quotient_norm_sq_line e₁ e₂ h₁ h₂
  refine ⟨hsq, fun _ => ?_⟩
  rw [h0.2 e₁ e₂ h₁ h₂] at hsq
  unfold kernelL
  set q := ‖(Submodule.Quotient.mk e₁ : EuclideanSpace ℂ (Fin 2) ⧸ ℂ ∙ e₂)‖
  have : (1 - ⟪blochVector e₁, blochVector e₂⟫_ℝ) / 2 = q ^ 2 := by rw [hsq]; ring
  rw [this, Real.log_pow]
  push_cast
  ring
end SectionNormLog
end GroundTheory.Heights₂.Heights.FlagBundles
