-- Prove2me | Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:07:12.450543+00:00
-- url     : https://prove2.me/theorems/d0387fea-3290-59a3-bea4-a383d0fab9e3
-- title:
--   Norm Diag Tangent Unit Frame Holomorphic Arc Le Statement
-- statement:
--   Definitions and structural lemmas for Norm Diag Tangent Unit Frame Holomorphic Arc Le Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLeStatement.lean

import Mathlib
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLe
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries


