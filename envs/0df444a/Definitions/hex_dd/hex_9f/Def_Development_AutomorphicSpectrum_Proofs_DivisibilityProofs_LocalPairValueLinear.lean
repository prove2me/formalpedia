-- Prove2me | Definitions.hex_dd.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairValueLinear
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairValueLinear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:36:45.23377+00:00
-- url     : https://prove2.me/theorems/dd9f9f08-7882-53e2-a7fb-5bd23d9aabf0
-- title:
--   Local Pair Value Linear
-- statement:
--   Definitions and structural lemmas for Local Pair Value Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairValueLinear.lean

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_6c.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumSupportEq
import Definitions.hex_ce.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EventualValue
import Definitions.hex_ff.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocPairValLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num.ValLin
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [DecidableEq K]
  {ι : K → Type} {σ : Type}
end GlobalTheory.CompanionTheory.Ar.Num.ValLin
namespace GlobalTheory.CompanionTheory.Ar.Num
end GlobalTheory.CompanionTheory.Ar.Num


