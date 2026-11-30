-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.germ_vanish_of_generic_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:45:21.783869+00:00
-- url     : https://prove2.me/submissions/f2e46bf4-e0ed-42fe-a0de-1c2e387b3307

import Mathlib
import Definitions.hex_bd.hex_09.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GermVanishesOfGenericVanishing
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericVanishingStalkVanishing
import Theorems.hex_06.hex_8d.Thm_PositivityTheory_UnitarySelfGeneration_germ_vanishes_of_generic_vanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo
namespace GlobalTheory.CompanionTheory.Ggeo
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsReduced X] (Ω O : Type) [Field Ω] [CommRing O] (ξ : Spec (CommRingCat.of Ω) ⟶ X), (∀ q : X, ξ (IsLocalRing.closedPoint Ω) ⤳ q) → ∀ (s₀ : X ⟶ Spec (CommRingCat.of O)) (gm : O →+* Ω), ξ ≫ s₀ = Spec.map (CommRingCat.ofHom gm) → ∀ (x : X) (a : O), gm a = 0 → (Spec.preimage (X.fromSpecStalk x ≫ s₀)).hom a = 0 :=
  PositivityTheory.UnitarySelfGeneration.germ_vanishes_of_generic_vanishing
end GlobalTheory.CompanionTheory.Ggeo
