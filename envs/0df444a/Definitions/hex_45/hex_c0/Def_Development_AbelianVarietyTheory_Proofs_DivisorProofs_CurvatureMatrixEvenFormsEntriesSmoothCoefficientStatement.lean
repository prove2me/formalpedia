-- Prove2me | Definitions.hex_45.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:25:32.59884+00:00
-- url     : https://prove2.me/theorems/45c0ba0e-18fb-51f8-a7c8-f24c9fb2dfd8
-- title:
--   Curvature Matrix Even Forms Entries Smooth Coefficient Statement
-- statement:
--   Definitions and structural lemmas for Curvature Matrix Even Forms Entries Smooth Coefficient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement.lean

import Mathlib
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficient
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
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


