-- Prove2me | Definitions.hex_f8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricGradedWeightFrameIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricGradedWeightFrameIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:49:16.084092+00:00
-- url     : https://prove2.me/theorems/f8ca6dca-0c1c-52cd-b151-f8969625a53f
-- title:
--   Flagged Bundle Metric Graded Weight Frame Independent Statement
-- statement:
--   Definitions and structural lemmas for Flagged Bundle Metric Graded Weight Frame Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlaggedBundleMetricGradedWeightFrameIndependentStatement.lean

import Mathlib
import Definitions.hex_f4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricGradedWeightFrameIndependent
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_7b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorLowerTriangularConjStatement
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorPosDefPropertiesStatement
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder


