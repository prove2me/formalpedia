-- Prove2me | solution 1 for GlobalTheory.T.localization_projective_kernel_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:38:02.635303+00:00
-- url     : https://prove2.me/submissions/62eb60d9-423f-446c-a81e-953e1b16c258

import Mathlib
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFinite
import Mathlib
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFiniteStatement
import Theorems.hex_3a.hex_50.Thm_GlobalTheory_finite_localized_ker_of_projective_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) →
  ∀ (n : ℕ) (π : (Fin n → A) →ₗ[A] M), Function.Surjective π →
  Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) (LinearMap.ker π)) := by
  first | exact @GlobalTheory.finite_localized_ker_of_projective_away | exact GlobalTheory.finite_localized_ker_of_projective_away | (intros; apply GlobalTheory.finite_localized_ker_of_projective_away <;> assumption)
end _root_.GlobalTheory.T
