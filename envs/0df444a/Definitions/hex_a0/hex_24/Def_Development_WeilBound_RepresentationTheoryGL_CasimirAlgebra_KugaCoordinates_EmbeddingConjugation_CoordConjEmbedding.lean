-- Prove2me | Definitions.hex_a0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_EmbeddingConjugation_CoordConjEmbedding
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_EmbeddingConjugation_CoordConjEmbedding
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:53.748315+00:00
-- url     : https://prove2.me/theorems/a024362d-1751-5b36-b310-6f61a87b8138
-- title:
--   Coord Conj Embedding
-- statement:
--   Definitions and structural lemmas for Coord Conj Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
namespace PositivityTheory.Rg.Cz.J
section
variable {E : Type} [Field E] [NumberField E]
end
end PositivityTheory.Rg.Cz.J
end


