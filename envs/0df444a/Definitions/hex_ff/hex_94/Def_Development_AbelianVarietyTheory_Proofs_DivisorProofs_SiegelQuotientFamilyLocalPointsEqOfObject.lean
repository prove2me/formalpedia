-- Prove2me | Definitions.hex_ff.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelQuotientFamilyLocalPointsEqOfObject
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelQuotientFamilyLocalPointsEqOfObject
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T06:12:45.969159+00:00
-- url     : https://prove2.me/theorems/ff94d32b-1f08-552a-9dc2-37d840383bff
-- title:
--   Siegel Quotient Family Local Points Eq Of Object
-- statement:
--   Definitions and structural lemmas for Siegel Quotient Family Local Points Eq Of Object, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelQuotientFamilyLocalPointsEqOfObject.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_8a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectPullbackLevelPowerCalculusStatement
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_62.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalRingHomExtOfInjectiveLocalHomStatement
import Definitions.hex_c1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftLocalPointAlongAffineFlatSurjectionStatement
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


