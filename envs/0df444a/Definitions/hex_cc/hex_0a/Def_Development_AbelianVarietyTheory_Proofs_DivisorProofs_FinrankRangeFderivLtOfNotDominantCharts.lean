-- Prove2me | Definitions.hex_cc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeFderivLtOfNotDominantCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeFderivLtOfNotDominantCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:31.06457+00:00
-- url     : https://prove2.me/theorems/cc0a8db8-50e5-5b7c-93c9-a5add24605c4
-- title:
--   Finrank Range Fderiv Lt Of Not Dominant Charts
-- statement:
--   Definitions and structural lemmas for Finrank Range Fderiv Lt Of Not Dominant Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeFderivLtOfNotDominantCharts.lean

import Mathlib
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeComplexPointsProperClosedChartFieldStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeFderivLtOfVolumeImageEqZero
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
namespace GlobalTheory
end GlobalTheory


