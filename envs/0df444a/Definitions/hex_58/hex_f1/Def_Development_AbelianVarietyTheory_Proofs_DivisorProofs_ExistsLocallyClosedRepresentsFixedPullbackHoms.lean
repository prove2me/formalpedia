-- Prove2me | Definitions.hex_58.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyClosedRepresentsFixedPullbackHoms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyClosedRepresentsFixedPullbackHoms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:24:09.536047+00:00
-- url     : https://prove2.me/theorems/58f118f4-8a7c-5a82-a810-5f7910b7e320
-- title:
--   Exists Locally Closed Represents Fixed Pullback Homs
-- statement:
--   Definitions and structural lemmas for Exists Locally Closed Represents Fixed Pullback Homs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocallyClosedRepresentsFixedPullbackHoms.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSectionsProductBaseChangeStatement
import Definitions.hex_dd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismMatrixUniqueFixedPullbackStatement
import Definitions.hex_fa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismsSameMatrixIsomorphicTestDataStatement
import Definitions.hex_6b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocallyClosedUniversalHomMatrixSchemeStatement
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestPullbackStatement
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
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
noncomputable section
namespace GlobalTheory.HomFixMat
end GlobalTheory.HomFixMat


