-- Prove2me | solution 1 for GlobalTheory.T.algHom_localizationAtPrime_factors_through_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:43.514268+00:00
-- url     : https://prove2.me/submissions/9e6b1bb3-41de-4130-9701-f297c0629c79

import Mathlib
import Definitions.hex_72.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAway
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAwayStatement
import Theorems.hex_c7.hex_31.Thm_GlobalTheory_FactorAway_factor_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra.FinitePresentation R A] (p : Ideal B) [p.IsPrime] (φ : A →ₐ[R] Localization.AtPrime p), ∃ (g : B) (hg : g ∉ p) (ψ : A →ₐ[R] Localization.Away g), ∀ a, Localization.awayLift (algebraMap B (Localization.AtPrime p)) g (IsLocalization.map_units (Localization.AtPrime p) (⟨g, hg⟩ : p.primeCompl)) (ψ a) = φ a := by
  first | exact @GlobalTheory.FactorAway.factor_away | exact GlobalTheory.FactorAway.factor_away | (intros; apply GlobalTheory.FactorAway.factor_away <;> assumption)
end _root_.GlobalTheory.T
