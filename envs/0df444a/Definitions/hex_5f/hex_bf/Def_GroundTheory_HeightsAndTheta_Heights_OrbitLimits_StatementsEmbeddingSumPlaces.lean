-- Prove2me | Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:04.300173+00:00
-- url     : https://prove2.me/theorems/5fbf00bc-3679-580c-b2d2-4d5af6f5ef81
-- title:
--   Statements Embedding Sum Places
-- statement:
--   Definitions and structural lemmas for Statements Embedding Sum Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsEmbeddingSumPlaces.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace
def EmbeddingSumPlaces.Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (F →+* ℂ) → ℝ),
    (∀ σ, g (ComplexEmbedding.conjugate σ) = g σ) →
      ∑ σ : F →+* ℂ, g σ = ∑ w : InfinitePlace F, (mult w : ℝ) * g w.embedding
end GroundTheory.Heights₂.Heights.Targets


