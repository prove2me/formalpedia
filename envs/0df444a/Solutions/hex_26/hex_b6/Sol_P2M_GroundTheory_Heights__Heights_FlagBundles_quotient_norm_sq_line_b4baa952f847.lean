-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_sq_line_b4baa952f847
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:12:21.717216+00:00
-- url     : https://prove2.me/submissions/4cce634e-5b8e-40ce-a00b-ac4d5a09587d

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1f.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSectionNormLog
import Theorems.hex_d2.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_eq_norm_sub_starProjection_9878a3736b6f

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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) :
    ‖(Submodule.Quotient.mk e₁ : E ⧸ ℂ ∙ e₂)‖ ^ 2 = 1 - ‖⟪e₁, e₂⟫_ℂ‖ ^ 2 := by
  rw [quotient_norm_eq_norm_sub_starProjection, Submodule.starProjection_unit_singleton ℂ h₂,
    @norm_sub_sq ℂ, inner_smul_right, norm_smul, h₁, h₂, mul_one, ← inner_conj_symm e₁ e₂,
    Complex.norm_conj, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [RCLike.re_to_complex, Complex.ofReal_re]
  ring
end GroundTheory.Heights₂.Heights.FlagBundles
