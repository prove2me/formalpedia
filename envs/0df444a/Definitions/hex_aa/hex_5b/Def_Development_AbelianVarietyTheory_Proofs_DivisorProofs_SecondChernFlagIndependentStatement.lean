-- Prove2me | Definitions.hex_aa.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFlagIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFlagIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:55:48.59987+00:00
-- url     : https://prove2.me/theorems/aa5b9676-d159-58e9-ac48-796a8780b55c
-- title:
--   Second Chern Flag Independent Statement
-- statement:
--   Definitions and structural lemmas for Second Chern Flag Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernFlagIndependentStatement.lean

import Mathlib
import Definitions.hex_8e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFlagIndependent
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


