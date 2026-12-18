-- Prove2me | Definitions.hex_1f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:03.997898+00:00
-- url     : https://prove2.me/theorems/1f0ae8b9-6054-5fc6-8cb9-32ec6a20eeb8
-- title:
--   Lie Generic Eigen Metric Bound Statement
-- statement:
--   Definitions and structural lemmas for Lie Generic Eigen Metric Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieGenericEigenMetricBoundStatement.lean

import Mathlib
import Definitions.hex_42.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricBound
import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical


