-- Prove2me | Definitions.hex_a6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticBiextensionChartComplexPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticBiextensionChartComplexPointStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:57:06.921741+00:00
-- url     : https://prove2.me/theorems/a68c3dbc-7162-478d-8232-28ac88db6110
-- title:
--   Exists Analytic Biextension Chart Complex Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Analytic Biextension Chart Complex Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsAnalyticBiextensionChartComplexPointStatement.lean

import Mathlib
import Definitions.hex_b7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticBiextensionChartComplexPoint
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory


