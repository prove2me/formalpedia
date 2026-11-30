-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwModule.finite_twMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:38.352163+00:00
-- url     : https://prove2.me/submissions/932ba402-9d33-419e-a65a-99df099dd53a

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
import Theorems.hex_62.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_twOut_surjective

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
theorem _root_.solution [Module.Finite O L] : Module.Finite O (TwMod s L) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O L
  exact Module.Finite.of_surjective _ (twOut_surjective s L f hf)
end GlobalTheory.CompanionTheory.Ar.TwModule
