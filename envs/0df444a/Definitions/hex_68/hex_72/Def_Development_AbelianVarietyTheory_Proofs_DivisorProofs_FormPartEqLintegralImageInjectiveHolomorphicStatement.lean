-- Prove2me | Definitions.hex_68.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartEqLintegralImageInjectiveHolomorphicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartEqLintegralImageInjectiveHolomorphicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:25.297479+00:00
-- url     : https://prove2.me/theorems/6872b071-9bfd-59d2-a76b-5c1009ddd659
-- title:
--   Form Part Eq Lintegral Image Injective Holomorphic Statement
-- statement:
--   Definitions and structural lemmas for Form Part Eq Lintegral Image Injective Holomorphic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartEqLintegralImageInjectiveHolomorphicStatement.lean

import Mathlib
import Definitions.hex_bd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartEqLintegralImageInjectiveHolomorphic
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical


