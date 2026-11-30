-- Prove2me | Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasisStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:20:31.914791+00:00
-- url     : https://prove2.me/theorems/85fa75c9-77e8-5fcd-bbc3-b778b36901b2
-- title:
--   Separated Embeddings Directions Typed Basis Statement
-- statement:
--   Definitions and structural lemmas for Separated Embeddings Directions Typed Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SeparatedEmbeddingsDirectionsTypedBasisStatement.lean

import Mathlib
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasis
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ


