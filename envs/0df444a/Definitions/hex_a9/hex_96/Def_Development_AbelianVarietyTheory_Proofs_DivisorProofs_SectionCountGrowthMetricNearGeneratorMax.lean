-- Prove2me | Definitions.hex_a9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionCountGrowthMetricNearGeneratorMax
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionCountGrowthMetricNearGeneratorMax
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:32.128826+00:00
-- url     : https://prove2.me/theorems/a9968c24-bd54-5814-ad70-3b45bcae61b0
-- title:
--   Section Count Growth Metric Near Generator Max
-- statement:
--   Definitions and structural lemmas for Section Count Growth Metric Near Generator Max, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionCountGrowthMetricNearGeneratorMax.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountGrowthExponentialRadiiStatement
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFunctionFieldQuotientSubfieldEqDegreeStatement
import Definitions.hex_82.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLowerBoundCountRankAmpleStatement
import Definitions.hex_1b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelUpperBoundCountRankAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


