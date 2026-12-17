-- Prove2me | Definitions.hex_ab.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernTensorAddStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernTensorAddStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:00:00.259797+00:00
-- url     : https://prove2.me/theorems/abbd21ea-07b3-5a99-a93d-c933e50575b7
-- title:
--   First Chern Tensor Add Statement
-- statement:
--   Definitions and structural lemmas for First Chern Tensor Add Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernTensorAddStatement.lean

import Mathlib
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernTensorAdd
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical


