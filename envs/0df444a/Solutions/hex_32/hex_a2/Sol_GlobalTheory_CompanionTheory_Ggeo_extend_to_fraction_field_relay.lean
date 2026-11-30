-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.extend_to_fraction_field_relay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:51.177065+00:00
-- url     : https://prove2.me/submissions/8266d293-2a10-4382-954c-b42e33972973

import Mathlib
import Definitions.hex_b8.hex_be.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ExtendsToFractionField
import Definitions.hex_c0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExtendToFractionField
import Theorems.hex_4e.hex_49.Thm_PositivityTheory_UnitarySelfGeneration_extends_to_fraction_field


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
theorem _root_.solution : ∀ (O F L : Type) [CommRing O] [Field F] [CommRing L] (β : O →+* F) (θ : O →+* L), Subfield.closure (Set.range β) = ⊤ → (∀ b, β b ≠ 0 → IsUnit (θ b)) → (∀ a, β a = 0 → θ a = 0) → ∃ χ : F →+* L, χ.comp β = θ :=
  PositivityTheory.UnitarySelfGeneration.extends_to_fraction_field
end GlobalTheory.CompanionTheory.Ggeo
