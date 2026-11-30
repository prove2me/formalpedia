-- Prove2me | solution 1 for GlobalTheory.SympBase.isUnit_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:21:16.798177+00:00
-- url     : https://prove2.me/submissions/decd5afd-bb26-4588-980b-4e224f219013

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Theorems.hex_09.hex_81.Thm_GlobalTheory_SympBase_rel_H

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
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
open ComplexOrder
namespace GlobalTheory.SympBase
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    IsUnit (den γ τ) := by
  rw [← mulVec_injective_iff_isUnit]
  have hp := (GlobalTheory.IndefiniteRowSideFullHecke.PluriharmonicHolomorphic.posDef_im_iff hτ.1).1 hτ.2
  have : ∀ v, den γ τ *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra h0
    have := hp.dotProduct_mulVec_pos h0
    rw [← rel_H γ, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      sub_zero, dotProduct_smul, dotProduct_mulVec, ← star_mulVec, hv] at this
    simp at this
  intro a b hab
  exact sub_eq_zero.1 (this _ (by rw [mulVec_sub]; exact sub_eq_zero.2 hab))
end GlobalTheory.SympBase
