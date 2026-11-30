-- Prove2me | Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormDividingWeightSumEqOfModelPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormDividingWeightSumEqOfModelPointStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:42.20406+00:00
-- url     : https://prove2.me/theorems/44028da5-e7f9-58c6-9421-e4ae9f3edfed
-- title:
--   Norm Dividing Weight Sum Eq Of Model Point Statement
-- statement:
--   Definitions and structural lemmas for Norm Dividing Weight Sum Eq Of Model Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormDividingWeightSumEqOfModelPointStatement.lean

import Mathlib
import Definitions.hex_91.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormDividingWeightSumEqOfModelPoint
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical


