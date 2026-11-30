-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionPerm_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:59:29.616794+00:00
-- url     : https://prove2.me/submissions/acb33207-0321-41ee-ad75-dbe3999467f1

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (i : Fin T) :
    completionPerm data₁ data₂ hdistinct₁ hdistinct₂ (data₁.sigma i.val) =
      data₂.sigma i.val :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair
    (completionSigmaEmbedding data₁ hdistinct₁)
    (completionSigmaEmbedding data₂ hdistinct₂)
    (completionSigmaEmbedding data₁ hdistinct₁).injective
    (completionSigmaEmbedding data₂ hdistinct₂).injective) i
end V7.Stage5AboveTwoLowerS5A2Envelope
