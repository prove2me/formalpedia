-- Prove2me | solution 1 for GlobalTheory.T.exists_linearEquiv_descends_det_of_preserves_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:32:14.648217+00:00
-- url     : https://prove2.me/submissions/00ed7eeb-455e-428d-85dc-33953abf55e8

import Mathlib
import Definitions.hex_0b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImage
import Mathlib
import Definitions.hex_bd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImageStatement
import Theorems.hex_e4.hex_11.Thm_GlobalTheory_linearEquiv_descends_of_preserves_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (f : K →+* ℂ) (u : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)), (∀ v : ι → K, ∃ v' : ι → K, u (fun i => f (v i)) = fun i => f (v' i)) → ∃ g : (ι → K) ≃ₗ[K] (ι → K), (∀ v, u (fun i => f (v i)) = fun i => f (g v i)) ∧ LinearMap.det (u : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = f (LinearMap.det (g : (ι → K) →ₗ[K] (ι → K))) := by
  first | exact @GlobalTheory.linearEquiv_descends_of_preserves_image | exact GlobalTheory.linearEquiv_descends_of_preserves_image | (intros; apply GlobalTheory.linearEquiv_descends_of_preserves_image <;> assumption)
end _root_.GlobalTheory.T
