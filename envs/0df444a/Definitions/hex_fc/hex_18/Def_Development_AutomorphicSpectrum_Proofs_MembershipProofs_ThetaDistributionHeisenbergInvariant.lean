-- Prove2me | Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:00.66249+00:00
-- url     : https://prove2.me/theorems/fc181403-d916-52ce-926a-0c40e27b565e
-- title:
--   Theta Distribution Heisenberg Invariant
-- statement:
--   Definitions and structural lemmas for Theta Distribution Heisenberg Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionHeisenbergInvariant.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_ed.hex_19.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInfiniteAdelicCharNeOne
import Definitions.hex_28.hex_3b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorialTendstoZero
import Definitions.hex_a2.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.AdeleAnn
open GroundTheory.Global
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.AdeleAnn


