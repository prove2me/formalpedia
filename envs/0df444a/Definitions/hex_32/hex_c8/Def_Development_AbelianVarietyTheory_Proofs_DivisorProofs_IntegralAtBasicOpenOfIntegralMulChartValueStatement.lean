-- Prove2me | Definitions.hex_32.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtBasicOpenOfIntegralMulChartValueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtBasicOpenOfIntegralMulChartValueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:49:50.813007+00:00
-- url     : https://prove2.me/theorems/32c8bee1-afdf-54cf-9368-424685482748
-- title:
--   Integral At Basic Open Of Integral Mul Chart Value Statement
-- statement:
--   Definitions and structural lemmas for Integral At Basic Open Of Integral Mul Chart Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAtBasicOpenOfIntegralMulChartValueStatement.lean

import Mathlib
import Definitions.hex_c5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtBasicOpenOfIntegralMulChartValue
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


