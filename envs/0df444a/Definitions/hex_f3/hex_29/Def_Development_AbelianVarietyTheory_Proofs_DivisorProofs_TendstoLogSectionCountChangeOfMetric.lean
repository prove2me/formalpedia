-- Prove2me | Definitions.hex_f3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogSectionCountChangeOfMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogSectionCountChangeOfMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:59:32.345191+00:00
-- url     : https://prove2.me/theorems/f3290c50-ffcf-51ff-975b-74ddea21e9a1
-- title:
--   Tendsto Log Section Count Change Of Metric
-- statement:
--   Definitions and structural lemmas for Tendsto Log Section Count Change Of Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoLogSectionCountChangeOfMetric.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_ad.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVolumeDensityChartProjArithStatement
import Definitions.hex_8d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupNormBallCountAsymptoticGramDeterminantStatement
import Definitions.hex_7d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogDetGramChangeSemiPositiveMetricStatement
import Definitions.hex_2f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaiseFirstWeightSectionsLociValuesNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


