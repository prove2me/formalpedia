-- Prove2me | Definitions.hex_39.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthLoc
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:16:26.478313+00:00
-- url     : https://prove2.me/theorems/397c6fd5-da1c-5933-823b-ce6731735e94
-- title:
--   growth Loc
-- statement:
--   Definitions and structural lemmas for growth Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/growthLoc.lean

import Mathlib
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic.AutomorphicForm
namespace Ad3.GA.Gr
def SumBd (E : Type*) [NormedField E] (c : ℝ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → E) (r : ℝ), s.card ≤ 6 → 0 ≤ r → (∀ i ∈ s, ‖f i‖ ≤ r) →
    ‖∑ i ∈ s, f i‖ ≤ c * r
variable {E : Type*} [NormedField E] {c : ℝ}
end Ad3.GA.Gr


