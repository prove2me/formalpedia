-- Prove2me | Definitions.hex_f6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonvanishingOverClosedPointFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonvanishingOverClosedPointFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:07:33.803033+00:00
-- url     : https://prove2.me/theorems/f6c3953c-7302-5240-bb30-6447c0714f37
-- title:
--   Exists Section Nonvanishing Over Closed Point Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Nonvanishing Over Closed Point Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionNonvanishingOverClosedPointFibreStatement.lean

import Mathlib
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonvanishingOverClosedPointFibre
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


