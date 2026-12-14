-- Prove2me | Definitions.hex_48.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:39:58.056116+00:00
-- url     : https://prove2.me/theorems/48dd480e-414a-523b-92ab-a95d0cddf8ee
-- title:
--   Integral Of Integral At Fibre Generic Point Statement
-- statement:
--   Definitions and structural lemmas for Integral Of Integral At Fibre Generic Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfIntegralAtFibreGenericPointStatement.lean

import Mathlib
import Definitions.hex_31.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPoint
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


