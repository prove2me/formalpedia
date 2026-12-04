-- Prove2me | Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramedPointDiagonalBiextensionIsoCompati
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramedPointDiagonalBiextensionIsoCompati
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:49.473369+00:00
-- url     : https://prove2.me/theorems/fc361c84-7ff7-58b0-a6bd-94fcfa4a3622
-- title:
--   Integral Framed Point Diagonal Biextension Iso Compati
-- statement:
--   Definitions and structural lemmas for Integral Framed Point Diagonal Biextension Iso Compati, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/IntegralFramedPointDiagonalBiextensionIsoCompati.lean

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_07.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAbelianSchemePullbackUniversalTriple
import Definitions.hex_3c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PrimitiveIsoGPassesToPullbackStatement
import Definitions.hex_c2.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PrimitiveIsoGUniqueOnAbelianStatement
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
namespace GlobalTheory
end GlobalTheory


