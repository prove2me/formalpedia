-- Prove2me | solution 1 for GlobalTheory.T.absNorm_modEq_pow_of_rayRel_powMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:18.345695+00:00
-- url     : https://prove2.me/submissions/1c625e88-dfa9-4b32-a5d9-e238c56786bf

import Mathlib
import Definitions.hex_e7.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormModEqOfRayRelPowMod
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_c4.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormModEqOfRayRelPowModStatement
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_CompanionTheory_RayFacts_absNorm_modEq_of_rayRel_powMod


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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (l m : ℕ) (I J : Ideal (𝓞 F)), RayRel F (powMod F l m) I J → Ideal.absNorm I ≡ Ideal.absNorm J [MOD l ^ m] := by
  first | exact @GlobalTheory.CompanionTheory.RayFacts.absNorm_modEq_of_rayRel_powMod | exact GlobalTheory.CompanionTheory.RayFacts.absNorm_modEq_of_rayRel_powMod | (intros; apply GlobalTheory.CompanionTheory.RayFacts.absNorm_modEq_of_rayRel_powMod <;> assumption)
end _root_.GlobalTheory.T
