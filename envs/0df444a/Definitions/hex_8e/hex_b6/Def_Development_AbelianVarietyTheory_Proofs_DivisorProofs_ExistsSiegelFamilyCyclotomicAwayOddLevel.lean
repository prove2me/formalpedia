-- Prove2me | Definitions.hex_8e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelFamilyCyclotomicAwayOddLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelFamilyCyclotomicAwayOddLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:47:43.549378+00:00
-- url     : https://prove2.me/theorems/8eb629f4-4e03-5135-b618-de1cac41840c
-- title:
--   Exists Siegel Family Cyclotomic Away Odd Level
-- statement:
--   Definitions and structural lemmas for Exists Siegel Family Cyclotomic Away Odd Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelFamilyCyclotomicAwayOddLevel.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_c0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSFamPrimePowSq
import Definitions.hex_ff.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberField
import Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtaleStatement
import Definitions.hex_ff.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyDeeperLevelOfDvdStatement
import Definitions.hex_77.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimesStatement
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
namespace GlobalTheory.SiegelTor
end GlobalTheory.SiegelTor


