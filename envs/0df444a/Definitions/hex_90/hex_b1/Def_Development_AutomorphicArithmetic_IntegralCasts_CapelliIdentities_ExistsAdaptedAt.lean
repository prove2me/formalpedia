-- Prove2me | Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsAdaptedAt
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsAdaptedAt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T17:28:57.057862+00:00
-- url     : https://prove2.me/theorems/90b1a8e6-dc5c-5834-8729-33186172c58e
-- title:
--   Exists Adapted At
-- statement:
--   Definitions and structural lemmas for Exists Adapted At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsAdaptedAt.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a0.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignatureBlockDiagonal
import Definitions.hex_02.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermitianPositiveSymplectic
import Definitions.hex_74.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceEqSumReCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Reformulated.B.Gwb8
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GroundTheory.Automorphic
  GroundTheory.Heights₂.Heights.FiniteCovolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ}
end UpperTheory.Reformulated.B.Gwb8


