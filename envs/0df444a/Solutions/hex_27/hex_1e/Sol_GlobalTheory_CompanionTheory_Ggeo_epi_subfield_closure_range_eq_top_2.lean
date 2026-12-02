-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:43.446423+00:00
-- url     : https://prove2.me/submissions/a3cc9e51-59df-4acd-9f3f-a5b0715f14a6

import Mathlib
import Definitions.hex_c0.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SubfieldClosureEqTopOfEpi
import Definitions.hex_d3.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosure
import Theorems.hex_41.hex_61.Thm_PositivityTheory_UnitarySelfGeneration_subfield_closure_eq_top_of_epi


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
theorem _root_.solution : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F),
    (∀ (T : Type) [CommRing T] (g₁ g₂ : F →+* T), g₁.comp β = g₂.comp β → g₁ = g₂) →
    Subfield.closure (Set.range β) = ⊤ :=
  PositivityTheory.UnitarySelfGeneration.subfield_closure_eq_top_of_epi
end GlobalTheory.CompanionTheory.Ggeo
