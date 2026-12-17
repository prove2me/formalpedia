-- Prove2me | Definitions.hex_3b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormGradedLengthSubLogUnitNormSqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormGradedLengthSubLogUnitNormSqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:49:06.715567+00:00
-- url     : https://prove2.me/theorems/3b777e49-6751-50d8-8ee0-4f7604f87016
-- title:
--   Levi Form Graded Length Sub Log Unit Norm Sq Statement
-- statement:
--   Definitions and structural lemmas for Levi Form Graded Length Sub Log Unit Norm Sq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormGradedLengthSubLogUnitNormSqStatement.lean

import Mathlib
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormGradedLengthSubLogUnitNormSq
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_49.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorGradedLengthSmooth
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


