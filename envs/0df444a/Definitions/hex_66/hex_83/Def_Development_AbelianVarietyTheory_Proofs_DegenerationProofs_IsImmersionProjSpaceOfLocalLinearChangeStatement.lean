-- Prove2me | Definitions.hex_66.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChangeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:44:06.123711+00:00
-- url     : https://prove2.me/theorems/66833b6a-8100-56ab-9205-a3b0378e9175
-- title:
--   Is Immersion Proj Space Of Local Linear Change Statement
-- statement:
--   Definitions and structural lemmas for Is Immersion Proj Space Of Local Linear Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsImmersionProjSpaceOfLocalLinearChangeStatement.lean

import Mathlib
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical


