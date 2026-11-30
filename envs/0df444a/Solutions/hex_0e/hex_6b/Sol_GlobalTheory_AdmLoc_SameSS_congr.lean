-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameSS.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:56:39.565843+00:00
-- url     : https://prove2.me/submissions/e84250a4-d92e-4f53-b3b2-f7c26569e6e9

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact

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
theorem _root_.solution (h : SameSS α α') (e : A ≃ₗ[O] C) (he : ∀ g x, e (α g x) = γ g (e x))
    (e' : A' ≃ₗ[O] C') (he' : ∀ g x, e' (α' g x) = γ' g (e' x)) : SameSS γ γ' :=
  SameFactors.congr h (equivAsModule e he) (equivAsModule e' he')
end SameSS
end GlobalTheory.AdmLoc
