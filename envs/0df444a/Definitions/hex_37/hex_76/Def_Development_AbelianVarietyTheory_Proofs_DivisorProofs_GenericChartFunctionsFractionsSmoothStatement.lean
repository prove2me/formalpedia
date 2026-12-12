-- Prove2me | Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmoothStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:32:17.536092+00:00
-- url     : https://prove2.me/theorems/3776f06c-429d-5032-9b12-8665f53d99ed
-- title:
--   Generic Chart Functions Fractions Smooth Statement
-- statement:
--   Definitions and structural lemmas for Generic Chart Functions Fractions Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmoothStatement.lean

import Mathlib
import Definitions.hex_a8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmooth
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


