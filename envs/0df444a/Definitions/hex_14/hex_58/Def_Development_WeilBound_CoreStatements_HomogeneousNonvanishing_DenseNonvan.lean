-- Prove2me | Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:16:43.962188+00:00
-- url     : https://prove2.me/theorems/14583544-e41c-512b-af14-3e77e2703399
-- title:
--   Dense Nonvan
-- statement:
--   Definitions and structural lemmas for Dense Nonvan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/DenseNonvan.lean

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Definitions.hex_b8.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_JPull
import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RHolmap
import Definitions.hex_d2.hex_b8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NonvanishingDense
import Definitions.hex_06.hex_71.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RPluri
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace PositivityTheory.UnitarySelfGeneration
end PositivityTheory.UnitarySelfGeneration


