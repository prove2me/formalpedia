-- Prove2me | Definitions.hex_e1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelLowerLevelDescendsGaloisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelLowerLevelDescendsGaloisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:19:16.258084+00:00
-- url     : https://prove2.me/theorems/e1ce1e32-07e4-5e39-8438-0dbf33aab351
-- title:
--   Principal Siegel Lower Level Descends Galois Statement
-- statement:
--   Definitions and structural lemmas for Principal Siegel Lower Level Descends Galois Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSiegelLowerLevelDescendsGaloisStatement.lean

import Mathlib
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelLowerLevelDescendsGalois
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


