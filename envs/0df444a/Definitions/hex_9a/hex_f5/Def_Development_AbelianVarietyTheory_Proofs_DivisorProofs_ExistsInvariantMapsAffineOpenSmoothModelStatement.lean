-- Prove2me | Definitions.hex_9a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantMapsAffineOpenSmoothModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantMapsAffineOpenSmoothModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:04:52.623032+00:00
-- url     : https://prove2.me/theorems/9af5d3da-31e8-57d7-927c-811d86cf9b28
-- title:
--   Exists Invariant Maps Affine Open Smooth Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Invariant Maps Affine Open Smooth Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantMapsAffineOpenSmoothModelStatement.lean

import Mathlib
import Definitions.hex_90.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantMapsAffineOpenSmoothModel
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


