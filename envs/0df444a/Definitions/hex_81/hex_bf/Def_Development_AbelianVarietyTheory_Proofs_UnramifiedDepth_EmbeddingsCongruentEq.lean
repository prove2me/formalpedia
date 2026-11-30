-- Prove2me | Definitions.hex_81.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EmbeddingsCongruentEq
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EmbeddingsCongruentEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:40:39.615641+00:00
-- url     : https://prove2.me/theorems/81bf65e5-a3f2-5f82-a107-bf4ca497cbff
-- title:
--   Embeddings Congruent Eq
-- statement:
--   Definitions and structural lemmas for Embeddings Congruent Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EmbeddingsCongruentEq.lean

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_00.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieTop
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open NumberField IsLocalRing Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
namespace GlobalTheory
end GlobalTheory


