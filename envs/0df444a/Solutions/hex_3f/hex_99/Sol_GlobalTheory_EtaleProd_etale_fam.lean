-- Prove2me | solution 1 for GlobalTheory.EtaleProd.etale_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:32.920082+00:00
-- url     : https://prove2.me/submissions/2029da39-e3b2-47d9-aeb4-9c4f1d2f76d5

import Mathlib
import Definitions.hex_6e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleProd
namespace GlobalTheory.EtaleProd
theorem _root_.solution (B A₁ A₂ : Type) [CommRing B] [CommRing A₁] [CommRing A₂] [Algebra B A₁] [Algebra B A₂]
    (h₁ : Algebra.Etale B A₁) (h₂ : Algebra.Etale B A₂) : ∀ i, Algebra.Etale B (fam A₁ A₂ i) :=
  Fin.cases h₁ (Fin.cases h₂ finZeroElim)
end GlobalTheory.EtaleProd
