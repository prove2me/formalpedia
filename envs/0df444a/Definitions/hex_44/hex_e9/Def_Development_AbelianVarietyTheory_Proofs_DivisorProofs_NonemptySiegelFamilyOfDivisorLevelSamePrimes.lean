-- Prove2me | Definitions.hex_44.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:51.910822+00:00
-- url     : https://prove2.me/theorems/44e996b1-f16d-5a5c-a892-292f3a5843b1
-- title:
--   Nonempty Siegel Family Of Divisor Level Same Primes
-- statement:
--   Definitions and structural lemmas for Nonempty Siegel Family Of Divisor Level Same Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptySiegelFamilyOfDivisorLevelSamePrimes.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtaleStatement
import Definitions.hex_6e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelLevelLoweringQuotientFamilyStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelQuotientFamilyLocalPointsEqOfObjectStatement
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelLoweringQuotientRepresentsReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
namespace GlobalTheory.SiegLev
end GlobalTheory.SiegLev


