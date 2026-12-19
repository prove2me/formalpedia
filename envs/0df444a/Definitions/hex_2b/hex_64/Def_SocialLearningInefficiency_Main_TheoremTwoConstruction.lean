-- Prove2me | Definitions.hex_2b.hex_64.Def_SocialLearningInefficiency_Main_TheoremTwoConstruction
-- name    : SocialLearningInefficiency_Main_TheoremTwoConstruction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:34:32.017192+00:00
-- url     : https://prove2.me/theorems/2b64bd68-ae1a-5483-be89-33fab9739696
-- title:
--   Clamped polynomial cutoff and contrarian transfer construction
-- statement:
--   For β between α and α+1 and c_t=ηt^(-1/β), the proof clamps the private-belief cutoff to [c_t,1-c_t] and implements it by the displayed contrarian transfer.
-- source:
--   arXiv:2602.08812v2, Constructed transfer scheme, pp. 26-27 (PDF pp. 26-27)

import Definitions.hex_9f.hex_07.Def_SocialLearningInefficiency_Main_FullDisclosure
import Definitions.hex_81.hex_ce.Def_SocialLearningInefficiency_Main_TransferScheme

noncomputable section

namespace SocialLearningInefficiency.Main

/-- The polynomial cutoff floor `c_t = η t^{-1/β}`, with Lean time `n` representing `t=n+1`. -/
def cutoffFloor (β η : ℝ) (n : ℕ) : ℝ :=
  η * Real.rpow (n + 1 : ℝ) (-1 / β)

/-- The clamped private-belief cutoff in the proof of Theorem 2. -/
def clampedCutoff (β η : ℝ) (n : ℕ) (π : ℝ) : ℝ :=
  if π ≥ 1 / 2 then max (cutoffFloor β η n) (1 - π)
  else min (1 - cutoffFloor β η n) (1 - π)

/-- The displayed contrarian offer implementing the clamped cutoff. -/
def constructedOffer (β η : ℝ) (n : ℕ) (π : ℝ) : ℝ :=
  let μ := clampedCutoff β η n π
  (1 - μ - π) / ((1 - μ) * (1 - π) + μ * π)

/-- A scheme agrees with the source's Theorem 2 construction under a given full-disclosure
process. This definition records the proof witness without narrowing Theorem 2's existential goal. -/
def ImplementsTheoremTwoConstruction {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    (p : DisclosurePolicy m) (τ : TransferScheme) (β η : ℝ) : Prop :=
  ∀ n ω, τ.offer n (p.socialBelief n ω) =
    constructedOffer β η n (p.plannerBelief n ω)

end SocialLearningInefficiency.Main


