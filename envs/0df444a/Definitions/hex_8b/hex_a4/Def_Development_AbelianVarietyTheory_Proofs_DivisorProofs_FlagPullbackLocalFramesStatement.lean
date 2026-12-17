-- Prove2me | Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFramesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:17.368896+00:00
-- url     : https://prove2.me/theorems/8ba4b81b-2d07-505d-b2c8-4172e33418ab
-- title:
--   Flag Pullback Local Frames Statement
-- statement:
--   Definitions and structural lemmas for Flag Pullback Local Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPullbackLocalFramesStatement.lean

import Mathlib
import Definitions.hex_40.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFrames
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


