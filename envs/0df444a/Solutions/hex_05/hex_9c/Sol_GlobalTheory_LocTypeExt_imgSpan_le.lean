-- Prove2me | solution 1 for GlobalTheory.LocTypeExt.imgSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:10:44.514084+00:00
-- url     : https://prove2.me/submissions/9929ed1b-770e-419d-8e10-b36092bf0f63

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_1a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjectiveStatement
import Definitions.hex_98.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL GlobalTheory.LocTypeGood
open GlobalTheory GlobalTheory.LocTypeExt
namespace GlobalTheory.LocTypeExt
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) (S : Submodule ℂ W)
    (h : ∀ T : V →ₗ[ℂ] W, (∀ g v, T (π g v) = ρ g (T v)) → ∀ v, T v ∈ S) : imgSpan π ρ ≤ S := by
  refine iSup_le fun T => iSup_le fun hT => ?_
  rintro _ ⟨v, rfl⟩
  exact h T (fun g v => LinearMap.congr_fun (hT g) v) v
end GlobalTheory.LocTypeExt
