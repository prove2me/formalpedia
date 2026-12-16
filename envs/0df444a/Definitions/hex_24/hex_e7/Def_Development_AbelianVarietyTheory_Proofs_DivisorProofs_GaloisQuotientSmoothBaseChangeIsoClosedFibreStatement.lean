-- Prove2me | Definitions.hex_24.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientSmoothBaseChangeIsoClosedFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientSmoothBaseChangeIsoClosedFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:55:17.571238+00:00
-- url     : https://prove2.me/theorems/24e76207-f5d5-5aec-946f-6e7444d5f03b
-- title:
--   Galois Quotient Smooth Base Change Iso Closed Fibre Statement
-- statement:
--   Definitions and structural lemmas for Galois Quotient Smooth Base Change Iso Closed Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisQuotientSmoothBaseChangeIsoClosedFibreStatement.lean

import Mathlib
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientSmoothBaseChangeIsoClosedFibre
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


