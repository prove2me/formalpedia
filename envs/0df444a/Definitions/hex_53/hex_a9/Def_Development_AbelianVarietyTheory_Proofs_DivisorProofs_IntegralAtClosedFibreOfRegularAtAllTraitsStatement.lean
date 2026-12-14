-- Prove2me | Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraitsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraitsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:08:30.162964+00:00
-- url     : https://prove2.me/theorems/53a9c932-b24b-56fd-b85c-ccd06ad9e60d
-- title:
--   Integral At Closed Fibre Of Regular At All Traits Statement
-- statement:
--   Definitions and structural lemmas for Integral At Closed Fibre Of Regular At All Traits Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAtClosedFibreOfRegularAtAllTraitsStatement.lean

import Mathlib
import Definitions.hex_7c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraits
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


