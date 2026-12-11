-- Prove2me | Definitions.hex_88.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteAlgClosedFieldDvrEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteAlgClosedFieldDvrEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:05:50.109965+00:00
-- url     : https://prove2.me/theorems/88d75f7a-2d4c-555b-8361-3ae4aab68650
-- title:
--   Exists Complete Alg Closed Field Dvr Embedding
-- statement:
--   Definitions and structural lemmas for Exists Complete Alg Closed Field Dvr Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteAlgClosedFieldDvrEmbedding.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.CompleteDvrToComplex
end GlobalTheory.CompleteDvrToComplex


