-- Prove2me | Definitions.hex_71.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbeddingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:57.087024+00:00
-- url     : https://prove2.me/theorems/71f706ee-beb8-5777-82bd-dfc20ec9ce71
-- title:
--   Mul Descends Near Closed Fibre Of Embedding Statement
-- statement:
--   Definitions and structural lemmas for Mul Descends Near Closed Fibre Of Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDescendsNearClosedFibreOfEmbeddingStatement.lean

import Mathlib
import Definitions.hex_97.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbedding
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


