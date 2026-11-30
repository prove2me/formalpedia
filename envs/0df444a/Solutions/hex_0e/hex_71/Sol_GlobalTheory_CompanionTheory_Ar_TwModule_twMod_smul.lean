-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwModule.twMod_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:56:00.433493+00:00
-- url     : https://prove2.me/submissions/ba15a4b9-bfaf-4a96-99fd-0ee6f80c16ac

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
namespace GlobalTheory.CompanionTheory.Ar.TwModule
theorem _root_.solution (c : O) (x : L) :
    (c • (show TwMod s L from x) : TwMod s L) = (show TwMod s L from s c • x) := rfl
end GlobalTheory.CompanionTheory.Ar.TwModule
