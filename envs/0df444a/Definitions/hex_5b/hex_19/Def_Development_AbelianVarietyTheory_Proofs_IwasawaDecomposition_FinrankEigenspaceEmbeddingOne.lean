-- Prove2me | Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:17:15.836513+00:00
-- url     : https://prove2.me/theorems/5b191667-bf9b-5eba-be70-000ae8774a28
-- title:
--   Finrank Eigenspace Embedding One
-- statement:
--   Definitions and structural lemmas for Finrank Eigenspace Embedding One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
namespace GlobalTheory
namespace EigenSplit
section RankOne
variable {E : Type} [Field E] [NumberField E] {K : Type} [CommRing K]
variable {ι : Type} [DecidableEq ι] {τ : ι → 𝓞 E →+* K}
end RankOne
end EigenSplit
end GlobalTheory


