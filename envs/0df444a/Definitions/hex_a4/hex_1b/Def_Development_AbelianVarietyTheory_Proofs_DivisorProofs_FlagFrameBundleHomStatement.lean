-- Prove2me | Definitions.hex_a4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHomStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHomStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:23.953546+00:00
-- url     : https://prove2.me/theorems/a41b5065-b549-52a8-8271-dcf4041a82c6
-- title:
--   Flag Frame Bundle Hom Statement
-- statement:
--   Definitions and structural lemmas for Flag Frame Bundle Hom Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHomStatement.lean

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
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


