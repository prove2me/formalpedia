-- Prove2me | Definitions.hex_8d.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CocpMain
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_CocpMain
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:43:46.920488+00:00
-- url     : https://prove2.me/theorems/8dac00d1-cf66-5b24-8670-def7d0df5057
-- title:
--   Cocp Main
-- statement:
--   Definitions and structural lemmas for Cocp Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CocpMain.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_b3.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishesStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
import Definitions.hex_b8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitsMulRelationRearrangeCommRing
import Definitions.hex_91.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestrictionStatement
import Definitions.hex_7e.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PderivZeroOfJetPthPowerDiffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.HtPt.Cocp
end PositivityTheory.HtPt.Cocp


