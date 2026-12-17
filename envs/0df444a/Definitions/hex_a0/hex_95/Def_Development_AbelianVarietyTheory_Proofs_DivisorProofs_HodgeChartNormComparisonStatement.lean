-- Prove2me | Definitions.hex_a0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartNormComparisonStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartNormComparisonStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:59:02.012218+00:00
-- url     : https://prove2.me/theorems/a095712f-6dd6-5b01-8015-22be277838ab
-- title:
--   Hodge Chart Norm Comparison Statement
-- statement:
--   Definitions and structural lemmas for Hodge Chart Norm Comparison Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartNormComparisonStatement.lean

import Mathlib
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartNormComparison
import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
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
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix


