-- Prove2me | Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:27:37.105503+00:00
-- url     : https://prove2.me/theorems/79fc5c38-4c97-58ec-bfc2-3fca263b5287
-- title:
--   Flag Frame Parahoric At Points
-- statement:
--   Definitions and structural lemmas for Flag Frame Parahoric At Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameParahoricAtPoints.lean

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


