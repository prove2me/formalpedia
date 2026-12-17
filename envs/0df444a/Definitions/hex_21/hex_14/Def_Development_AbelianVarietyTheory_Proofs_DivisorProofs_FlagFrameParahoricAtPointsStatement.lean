-- Prove2me | Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:01.748485+00:00
-- url     : https://prove2.me/theorems/2114c8b3-532f-577a-bb18-72525c0786d5
-- title:
--   Flag Frame Parahoric At Points Statement
-- statement:
--   Definitions and structural lemmas for Flag Frame Parahoric At Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameParahoricAtPointsStatement.lean

import Mathlib
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPoints
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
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
open CategoryTheory.Limits


