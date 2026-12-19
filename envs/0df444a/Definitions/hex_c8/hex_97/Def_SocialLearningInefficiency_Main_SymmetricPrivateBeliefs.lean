-- Prove2me | Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
-- name    : SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:04.623481+00:00
-- url     : https://prove2.me/theorems/c8976b32-d6fb-516a-b4ae-0792a9372d80
-- title:
--   Symmetry of conditional private-belief CDFs
-- statement:
--   The high-state CDF at q plus the low-state CDF at 1-q equals one for every q in [0,1].
-- source:
--   arXiv:2602.08812v2, Symmetry assumption (§2.1), p. 6 (PDF p. 6)

import Definitions.hex_7d.hex_96.Def_SocialLearningInefficiency_Main_Model

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Symmetry of the conditional private-belief CDFs around `1/2`. -/
def SymmetricPrivateBeliefs {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) 1, highCDF m q + lowCDF m (1 - q) = 1

end SocialLearningInefficiency.Main


