-- Prove2me | Definitions.hex_9c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingMulImageEqOfFieldPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingMulImageEqOfFieldPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:37.515781+00:00
-- url     : https://prove2.me/theorems/9c93a089-7a2d-58f8-86c7-15b0bae4e449
-- title:
--   Closed Fibre Embedding Mul Image Eq Of Field Point Statement
-- statement:
--   Definitions and structural lemmas for Closed Fibre Embedding Mul Image Eq Of Field Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreEmbeddingMulImageEqOfFieldPointStatement.lean

import Mathlib
import Definitions.hex_fa.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingMulImageEqOfFieldPoint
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


