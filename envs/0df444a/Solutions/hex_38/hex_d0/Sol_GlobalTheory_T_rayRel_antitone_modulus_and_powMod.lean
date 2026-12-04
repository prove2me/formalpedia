-- Prove2me | solution 1 for GlobalTheory.T.rayRel_antitone_modulus_and_powMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:33:42.798571+00:00
-- url     : https://prove2.me/submissions/a58a1695-e61d-4428-8ec2-6eecb89b6e3d

import Mathlib
import Definitions.hex_e2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowMod
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_2e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowModStatement
import Theorems.hex_cc.hex_4a.Thm_GlobalTheory_CompanionTheory_RayFacts_rayRel_mono_powMod_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], (∀ 𝔣 𝔣' I J : Ideal (𝓞 F), 𝔣' ≤ 𝔣 → RayRel F 𝔣' I J → RayRel F 𝔣 I J) ∧ (∀ l n m : ℕ, n ≤ m → powMod F l m ≤ powMod F l n) := by
  first | exact @GlobalTheory.CompanionTheory.RayFacts.rayRel_mono_powMod_anti | exact GlobalTheory.CompanionTheory.RayFacts.rayRel_mono_powMod_anti | (intros; apply GlobalTheory.CompanionTheory.RayFacts.rayRel_mono_powMod_anti <;> assumption)
end _root_.GlobalTheory.T
