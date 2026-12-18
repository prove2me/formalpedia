-- Prove2me | Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyExistsUniqueClassifySchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyExistsUniqueClassifySchemeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:57:10.992487+00:00
-- url     : https://prove2.me/theorems/201c45e5-0d7d-5748-be8e-f22e4117caa3
-- title:
--   Siegel Family Exists Unique Classify Scheme Statement
-- statement:
--   Definitions and structural lemmas for Siegel Family Exists Unique Classify Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFamilyExistsUniqueClassifySchemeStatement.lean

import Mathlib
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyExistsUniqueClassifyScheme
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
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


