-- Prove2me | Definitions.hex_ca.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointGenericFibreOfActsStarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointGenericFibreOfActsStarStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:07:26.899477+00:00
-- url     : https://prove2.me/theorems/ca8a6f92-6d71-5199-abbf-4d66db0dad79
-- title:
--   Rosati Adjoint Generic Fibre Of Acts Star Statement
-- statement:
--   Definitions and structural lemmas for Rosati Adjoint Generic Fibre Of Acts Star Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiAdjointGenericFibreOfActsStarStatement.lean

import Mathlib
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointGenericFibreOfActsStar
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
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


