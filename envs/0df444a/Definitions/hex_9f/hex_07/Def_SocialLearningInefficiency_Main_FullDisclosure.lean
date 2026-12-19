-- Prove2me | Definitions.hex_9f.hex_07.Def_SocialLearningInefficiency_Main_FullDisclosure
-- name    : SocialLearningInefficiency_Main_FullDisclosure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:31:14.557675+00:00
-- url     : https://prove2.me/theorems/9f074353-4f18-5bbc-8c0c-0c3092804178
-- title:
--   Full disclosure
-- statement:
--   Full disclosure means that the social belief equals the planner belief at every time and history.
-- source:
--   arXiv:2602.08812v2, Full disclosure (§2.2), p. 8 (PDF p. 8)

import Definitions.hex_5d.hex_ca.Def_SocialLearningInefficiency_Main_DisclosurePolicy

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Full disclosure reveals the planner's belief at every time and history. -/
def FullDisclosure {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    (p : DisclosurePolicy m) : Prop :=
  ∀ n ω, p.socialBelief n ω = p.plannerBelief n ω

end SocialLearningInefficiency.Main


