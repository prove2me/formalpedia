-- Prove2me | solution 1 for GlobalTheory.etale_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:49:50.995527+00:00
-- url     : https://prove2.me/submissions/b1108aed-53eb-4538-8ce5-e944934e3e80

import Mathlib
import Definitions.hex_6e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtale
import Theorems.hex_3f.hex_99.Thm_GlobalTheory_EtaleProd_etale_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open GlobalTheory.EtaleProd
namespace GlobalTheory
theorem _root_.solution : ∀ (B A₁ A₂ : Type) [CommRing B] [CommRing A₁] [CommRing A₂] [Algebra B A₁] [Algebra B A₂], Algebra.Etale B A₁ → Algebra.Etale B A₂ → Algebra.Etale B (A₁ × A₂) := by
  intro B A₁ A₂ _ _ _ _ _ h₁ h₂
  haveI := etale_fam B A₁ A₂ h₁ h₂
  exact Algebra.Etale.of_equiv
    (AlgEquiv.ofRingEquiv (R := B) (f := RingEquiv.piFinTwo (fam A₁ A₂)) fun _ => rfl)
end GlobalTheory
