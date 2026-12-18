-- Prove2me | Definitions.hex_a5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProperStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProperStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:39:38.310761+00:00
-- url     : https://prove2.me/theorems/a5853c5e-141c-5031-a686-3dee3af3e358
-- title:
--   Closed Fibre Projective Embedding Factors Proper Statement
-- statement:
--   Definitions and structural lemmas for Closed Fibre Projective Embedding Factors Proper Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreProjectiveEmbeddingFactorsProperStatement.lean

import Mathlib
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProper
import Mathlib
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


