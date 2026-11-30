-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameSS.congr_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:17:19.559773+00:00
-- url     : https://prove2.me/submissions/d54ef1f1-fbcb-4617-871c-b86d85f31ee4

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Theorems.hex_62.hex_15.Thm_GlobalTheory_AdmLoc_SameSS_refl
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}
namespace GlobalTheory.AdmLoc
namespace SameSS
theorem _root_.solution (h : SameSS α π) (e : A ≃ₗ[O] C) (he : ∀ g x, e (α g x) = γ g (e x)) : SameSS γ π :=
  h.congr e he (LinearEquiv.refl O M) fun _ _ => rfl
end SameSS
end GlobalTheory.AdmLoc
