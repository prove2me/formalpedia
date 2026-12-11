-- Prove2me | Definitions.hex_53.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqZeroOfPullbacksEqZeroArtinFibreProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqZeroOfPullbacksEqZeroArtinFibreProductStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:00:35.133359+00:00
-- url     : https://prove2.me/theorems/53d096b8-84f8-53ba-9a8f-5559dfe8ebd9
-- title:
--   Pic Eq Zero Of Pullbacks Eq Zero Artin Fibre Product Statement
-- statement:
--   Definitions and structural lemmas for Pic Eq Zero Of Pullbacks Eq Zero Artin Fibre Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqZeroOfPullbacksEqZeroArtinFibreProductStatement.lean

import Mathlib
import Definitions.hex_4d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqZeroOfPullbacksEqZeroArtinFibreProduct
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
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


