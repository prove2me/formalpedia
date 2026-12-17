-- Prove2me | Definitions.hex_e6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureEqOfIsometricProjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureEqOfIsometricProjStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:30:53.258489+00:00
-- url     : https://prove2.me/theorems/e66f0d54-b432-58e7-a5b0-58f728d9a94c
-- title:
--   Mixed Chern Form Signed Part Measure Eq Of Isometric Proj Statement
-- statement:
--   Definitions and structural lemmas for Mixed Chern Form Signed Part Measure Eq Of Isometric Proj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedChernFormSignedPartMeasureEqOfIsometricProjStatement.lean

import Mathlib
import Definitions.hex_49.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureEqOfIsometricProj
import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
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
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix


