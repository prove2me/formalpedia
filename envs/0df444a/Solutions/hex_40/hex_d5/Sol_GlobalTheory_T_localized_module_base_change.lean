-- Prove2me | solution 1 for GlobalTheory.T.localized_module_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:39.287681+00:00
-- url     : https://prove2.me/submissions/86fb4801-281d-487c-ade3-ace1488b305f

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Theorems.hex_20.hex_06.Thm_GlobalTheory_CompanionTheory_LocHom_isLocalizedModule_compRight_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R P C C' : Type) [CommRing R] [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C'] (f t : R) [AddCommGroup P] [Module R P]
  [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P] [Module.Finite (Localization.Away f) P]
  [Module.Projective (Localization.Away f) P], IsUnit (algebraMap R C f) → ∀ c : C →ₐ[R] C',
  IsLocalizedModule (Submonoid.powers t) c.toLinearMap →
  IsLocalizedModule (Submonoid.powers t) (LinearMap.compRight R c.toLinearMap : (P →ₗ[R] C) →ₗ[R] (P →ₗ[R] C')) := by
  first | exact @GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_compRight_away | exact GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_compRight_away | (intros; apply GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_compRight_away <;> assumption)
end _root_.GlobalTheory.T
