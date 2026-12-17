-- Prove2me | Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeComparisonStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeComparisonStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:09.871488+00:00
-- url     : https://prove2.me/theorems/65dd5ef2-2d53-5523-b6d2-27b3b4f91703
-- title:
--   Pair Cover Hodge Comparison Statement
-- statement:
--   Definitions and structural lemmas for Pair Cover Hodge Comparison Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeComparisonStatement.lean

import Mathlib
import Definitions.hex_10.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeComparison
import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical


