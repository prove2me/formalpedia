-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.k2iii_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:51:22.944261+00:00
-- url     : https://prove2.me/submissions/0bbd7c7c-95bc-4edf-83e9-0318e25ea896

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_59.hex_00.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_bc_iff
import Theorems.hex_11.hex_01.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_q_tD
import Theorems.hex_0f.hex_13.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fixed_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s)
    (X' : Submodule LL D) (v : Ks ⊗[LL] D) (hτ : ∀ j, tD D (Lev.τ j) v - v ∈ X'.baseChange Ks)
    (h : tD D Lev.σ v - v ∈ X'.baseChange Ks) :
    ∃ d : D, v - (1 : Ks) ⊗ₜ[LL] d ∈ X'.baseChange Ks := by
  have hfix : ∀ τ : Ks ≃ₐ[LL] Ks, tD D τ v - v ∈ X'.baseChange Ks →
      tD (D ⧸ X') τ ((X'.mkQ).lTensor Ks v) = (X'.mkQ).lTensor Ks v := by
    intro τ hτv
    rw [mem_bc_iff, map_sub, q_tD, sub_eq_zero] at hτv
    exact hτv
  obtain ⟨w, hw⟩ := fixed_all Lev ℓ s h1 ((X'.mkQ).lTensor Ks v) (hfix _ h) (fun j => hfix _ (hτ j))
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective X' w
  refine ⟨d, ?_⟩
  rw [mem_bc_iff, map_sub, hw, LinearMap.lTensor_tmul, Submodule.mkQ_apply, sub_self]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
