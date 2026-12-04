-- Prove2me | Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:25.997577+00:00
-- url     : https://prove2.me/theorems/3115d64c-0937-5640-86c4-bce689f7fd4b
-- title:
--   Exists Avoid One
-- statement:
--   Definitions and structural lemmas for Exists Avoid One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsAvoidOne.lean

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_95.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassGroupFiniteRepresentativesStatement
import Definitions.hex_a6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomainStatement
import Definitions.hex_33.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrizationStatement
import Definitions.hex_c8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationBis
import Definitions.hex_2a.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifferenceStatement
import Definitions.hex_2c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummableStatement
import Definitions.hex_6e.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoidingStatement
import Definitions.hex_4b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwistsStatement
import Definitions.hex_61.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassPrimeMultiplicationPermutationStatement
import Definitions.hex_7c.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaPrimeTwistSummableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
def classSeries {F : Type} [Field F] [NumberField F] (𝔣 𝔞 : Ideal (𝓞 F)) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞}, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
namespace GlobalTheory.CompanionTheory.Hypotheses₂
end GlobalTheory.CompanionTheory.Hypotheses₂


