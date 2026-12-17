-- Prove2me | Definitions.hex_a4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverCompatibilityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverCompatibilityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:36:57.981623+00:00
-- url     : https://prove2.me/theorems/a48578a9-1395-501d-8d75-eec7f27a2f08
-- title:
--   Pair Cover Compatibility Statement
-- statement:
--   Definitions and structural lemmas for Pair Cover Compatibility Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverCompatibilityStatement.lean

import Mathlib
import Definitions.hex_c4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverCompatibility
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


