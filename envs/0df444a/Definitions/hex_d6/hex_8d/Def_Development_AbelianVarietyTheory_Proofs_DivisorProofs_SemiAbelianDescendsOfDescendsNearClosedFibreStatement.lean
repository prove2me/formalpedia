-- Prove2me | Definitions.hex_d6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:20.785285+00:00
-- url     : https://prove2.me/theorems/d68d9a78-e69a-5799-8cb9-ae8baa3cbeef
-- title:
--   Semi Abelian Descends Of Descends Near Closed Fibre Statement
-- statement:
--   Definitions and structural lemmas for Semi Abelian Descends Of Descends Near Closed Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianDescendsOfDescendsNearClosedFibreStatement.lean

import Mathlib
import Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibre
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


