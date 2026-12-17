-- Prove2me | Definitions.hex_dc.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableLogNormSectionMixedChernForms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableLogNormSectionMixedChernForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:33:09.189643+00:00
-- url     : https://prove2.me/theorems/dc6e3624-3089-578f-abd0-52c4e09f73f6
-- title:
--   Integrable Log Norm Section Mixed Chern Forms
-- statement:
--   Definitions and structural lemmas for Integrable Log Norm Section Mixed Chern Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableLogNormSectionMixedChernForms.lean

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntegrableRegularVariety
import Definitions.hex_8a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnMixedChernFormDensityInChartStatement
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureComplOpenGenericPStatement
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureChartApplyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory Metric
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
namespace GlobalTheory.MixLogSec
end GlobalTheory.MixLogSec


