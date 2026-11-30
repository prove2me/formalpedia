-- Prove2me | Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasis
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:05:45.446897+00:00
-- url     : https://prove2.me/theorems/f22b2c3c-83c2-5a87-85cc-b8dd3d8fc0f6
-- title:
--   Separated Embeddings Directions Typed Basis
-- statement:
--   Definitions and structural lemmas for Separated Embeddings Directions Typed Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SeparatedEmbeddingsDirectionsTypedBasis.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_97.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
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
namespace GlobalTheory.SeparatedDirections
end GlobalTheory.SeparatedDirections


