-- Prove2me | Definitions.hex_5e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaExpressionEqOfWitnessesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaExpressionEqOfWitnessesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:36.123336+00:00
-- url     : https://prove2.me/theorems/5e14a4af-28ad-5196-be49-2da4abfb6d2b
-- title:
--   Theta Expression Eq Of Witnesses Statement
-- statement:
--   Definitions and structural lemmas for Theta Expression Eq Of Witnesses Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaExpressionEqOfWitnessesStatement.lean

import Mathlib
import Definitions.hex_82.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaExpressionEqOfWitnesses
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory


