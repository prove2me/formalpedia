-- Prove2me | Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
-- name    : GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:43.071147+00:00
-- url     : https://prove2.me/theorems/f0148ceb-a877-5c85-b3ce-e7a028343b3f
-- title:
--   Statements Sup Inf
-- statement:
--   Definitions and structural lemmas for Statements Sup Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/StatementsSupInf.lean

import Mathlib
import Definitions.hex_19.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Slopes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField
def DegreeSupInf.Statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K)
    (F G : Submodule (𝓞 K) E.carrier),
    E.degree F + E.degree G ≤ E.degree (F ⊔ G) + E.degree (F ⊓ G)
end GroundTheory.Heights₂.Heights


