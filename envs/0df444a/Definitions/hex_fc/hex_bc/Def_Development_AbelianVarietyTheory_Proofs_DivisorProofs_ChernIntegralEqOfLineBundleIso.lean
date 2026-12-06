-- Prove2me | Definitions.hex_fc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOfLineBundleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOfLineBundleIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T23:02:18.797699+00:00
-- url     : https://prove2.me/theorems/fcbc8bf0-f6ed-563c-a8c7-c1c868faf916
-- title:
--   Chern Integral Eq Of Line Bundle Iso
-- statement:
--   Definitions and structural lemmas for Chern Integral Eq Of Line Bundle Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernIntegralEqOfLineBundleIso.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_44.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassLineBundleWeightOfIsoStatement
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralTopIndependentOfSmoothWeightStatement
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


