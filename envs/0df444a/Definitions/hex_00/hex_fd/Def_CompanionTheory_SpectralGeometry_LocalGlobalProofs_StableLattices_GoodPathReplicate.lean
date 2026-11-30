-- Prove2me | Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T16:30:33.964472+00:00
-- url     : https://prove2.me/theorems/00fdb406-26cf-5d7f-84c3-3efee02db8cb
-- title:
--   Good Path Replicate
-- statement:
--   Definitions and structural lemmas for Good Path Replicate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh
namespace GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}
def blocks (m : Fin n → ℕ) (l : List (Fin n)) : List (Fin n) :=
  l.flatMap fun a => List.replicate (m a) a
end GlobalTheory.CompanionTheory.RgPath


