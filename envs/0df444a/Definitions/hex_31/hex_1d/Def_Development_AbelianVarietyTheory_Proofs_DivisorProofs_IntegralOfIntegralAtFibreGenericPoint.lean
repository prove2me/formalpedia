-- Prove2me | Definitions.hex_31.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:18:55.298248+00:00
-- url     : https://prove2.me/theorems/311deb34-8de9-5b17-ba32-7f83308fbd65
-- title:
--   Integral Of Integral At Fibre Generic Point
-- statement:
--   Definitions and structural lemmas for Integral Of Integral At Fibre Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfIntegralAtFibreGenericPoint.lean

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_19.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIntegralOfIntegralAtPointStatement
import Definitions.hex_f1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemNearFibreOfGenericPointStatement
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


