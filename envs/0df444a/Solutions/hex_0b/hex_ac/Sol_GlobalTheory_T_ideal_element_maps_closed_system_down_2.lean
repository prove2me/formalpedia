-- Prove2me | solution 2 for GlobalTheory.T.ideal_element_maps_closed_system_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:48:53.164513+00:00
-- url     : https://prove2.me/submissions/7eac99f1-a30b-4d16-a169-a1dc2a6cabea

import Mathlib
import Definitions.hex_2e.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDown
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_41.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDownStatement
import Theorems.hex_bb.hex_68.Thm_GlobalTheory_CompanionTheory_GE_Step_Maps_mapsDown_toFunctions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] {P : X.Modules}, P.IsQuasicoherent → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∀ a ∈ I, MapsDown S (toFunctions (X := X) (A := A) ⊤ a) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.Maps.mapsDown_toFunctions | exact GlobalTheory.CompanionTheory.GE.Step.Maps.mapsDown_toFunctions | (intros; apply GlobalTheory.CompanionTheory.GE.Step.Maps.mapsDown_toFunctions <;> assumption)
end _root_.GlobalTheory.T
