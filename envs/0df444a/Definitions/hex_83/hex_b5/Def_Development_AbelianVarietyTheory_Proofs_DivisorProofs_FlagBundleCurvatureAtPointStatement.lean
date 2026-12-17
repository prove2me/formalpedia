-- Prove2me | Definitions.hex_83.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCurvatureAtPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCurvatureAtPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:04:11.451609+00:00
-- url     : https://prove2.me/theorems/83b50eca-1ee5-5c0c-85e2-be3ed04def91
-- title:
--   Flag Bundle Curvature At Point Statement
-- statement:
--   Definitions and structural lemmas for Flag Bundle Curvature At Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleCurvatureAtPointStatement.lean

import Mathlib
import Definitions.hex_23.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCurvatureAtPoint
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_94.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCosSq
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
open scoped ComplexOrder


