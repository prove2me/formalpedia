-- Prove2me | Definitions.hex_96.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueCopiesOfSchemeCocycleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueCopiesOfSchemeCocycleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:11:40.519271+00:00
-- url     : https://prove2.me/theorems/96c7b1b5-7dd3-5648-bfe0-32fc751f8c97
-- title:
--   Exists Glue Copies Of Scheme Cocycle Statement
-- statement:
--   Definitions and structural lemmas for Exists Glue Copies Of Scheme Cocycle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueCopiesOfSchemeCocycleStatement.lean

import Mathlib
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueCopiesOfSchemeCocycle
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


