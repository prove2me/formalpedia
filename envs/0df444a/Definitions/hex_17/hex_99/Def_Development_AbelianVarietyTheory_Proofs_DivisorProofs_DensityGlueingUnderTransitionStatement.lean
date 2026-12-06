-- Prove2me | Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityGlueingUnderTransitionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityGlueingUnderTransitionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:20.187916+00:00
-- url     : https://prove2.me/theorems/1799e460-53ea-50d4-9d02-8fdca2d1fd3b
-- title:
--   Density Glueing Under Transition Statement
-- statement:
--   Definitions and structural lemmas for Density Glueing Under Transition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityGlueingUnderTransitionStatement.lean

import Mathlib
import Definitions.hex_11.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityGlueingUnderTransition
import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder


