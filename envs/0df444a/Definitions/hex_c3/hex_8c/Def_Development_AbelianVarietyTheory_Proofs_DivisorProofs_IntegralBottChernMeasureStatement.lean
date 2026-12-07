-- Prove2me | Definitions.hex_c3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernMeasureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernMeasureStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:30.499567+00:00
-- url     : https://prove2.me/theorems/c38cfa8c-47e1-5422-99ef-263199b07a17
-- title:
--   Integral Bott Chern Measure Statement
-- statement:
--   Definitions and structural lemmas for Integral Bott Chern Measure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBottChernMeasureStatement.lean

import Mathlib
import Definitions.hex_5b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernMeasure
import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder


