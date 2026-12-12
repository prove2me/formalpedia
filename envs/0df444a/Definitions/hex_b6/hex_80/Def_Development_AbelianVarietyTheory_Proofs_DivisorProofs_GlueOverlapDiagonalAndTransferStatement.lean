-- Prove2me | Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOverlapDiagonalAndTransferStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOverlapDiagonalAndTransferStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:55.483799+00:00
-- url     : https://prove2.me/theorems/b680a49d-8a57-541c-91ec-b51584838a78
-- title:
--   Glue Overlap Diagonal And Transfer Statement
-- statement:
--   Definitions and structural lemmas for Glue Overlap Diagonal And Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueOverlapDiagonalAndTransferStatement.lean

import Mathlib
import Definitions.hex_e8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOverlapDiagonalAndTransfer
import Mathlib
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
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


