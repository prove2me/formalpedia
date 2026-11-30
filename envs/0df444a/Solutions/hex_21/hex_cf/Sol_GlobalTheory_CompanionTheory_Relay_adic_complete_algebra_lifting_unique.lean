-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.adic_complete_algebra_lifting_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:10:26.329129+00:00
-- url     : https://prove2.me/submissions/4ba81e9f-4cb2-4380-9d75-8b6a10e55081

import Mathlib
import Definitions.hex_6c.hex_48.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProjectiveUnramifiedQuotient
import Definitions.hex_99.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AdicCompleteAlgebraLiftingUnique
import Theorems.hex_ce.hex_79.Thm_PositivityTheory_HtPt_Mi_algHom_of_system


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (R A B : Type) [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Module.Finite R A] (I : Ideal R) [IsAdicComplete I R] (f : ∀ e : ℕ, B →ₐ[R] A ⧸ (I ^ (e + 1)).map (algebraMap R A)), (∀ e (b : B) (a : A), Ideal.Quotient.mk _ a = f (e + 1) b → Ideal.Quotient.mk _ a = f e b) → ∃! g : B →ₐ[R] A, ∀ e b, Ideal.Quotient.mk _ (g b) = f e b := by
  first | exact @PositivityTheory.HtPt.Mi.algHom_of_system | exact PositivityTheory.HtPt.Mi.algHom_of_system
end _root_.GlobalTheory.CompanionTheory.Relay
