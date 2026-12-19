-- Prove2me | Definitions.hex_5d.hex_ca.Def_SocialLearningInefficiency_Main_DisclosurePolicy
-- name    : SocialLearningInefficiency_Main_DisclosurePolicy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:06.32456+00:00
-- url     : https://prove2.me/theorems/5dcad955-a0b6-5dc8-bbcf-ceecadb11188
-- title:
--   Bayes-plausible stochastic information disclosure
-- statement:
--   A disclosure policy supplies the planner belief π_n and social belief ν_n on the trajectory space, permits stochastic and partial disclosure, and satisfies E[π_n | ν_n]=ν_n; the requirement that ν_n is a garbling of the planner's history is imposed in the process (BeliefUpdates), where the action history is available.
-- source:
--   arXiv:2602.08812v2, Information disclosure policy (§2.2), p. 8 (PDF p. 8)

import Definitions.hex_7d.hex_96.Def_SocialLearningInefficiency_Main_Model

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SocialLearningInefficiency.Main

/-- A possibly randomized disclosure process represented on the trajectory space.
The `lintegral` identity is `E[π_t | ν_t] = ν_t` tested on every Borel event of `ν_t`. -/
structure DisclosurePolicy {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) where
  plannerBelief : ℕ → Ω → ℝ
  socialBelief : ℕ → Ω → ℝ
  measurable_planner : ∀ n, Measurable (plannerBelief n)
  measurable_social : ∀ n, Measurable (socialBelief n)
  planner_range : ∀ n ω, plannerBelief n ω ∈ Set.Icc (0 : ℝ) 1
  social_range : ∀ n ω, socialBelief n ω ∈ Set.Icc (0 : ℝ) 1
  bayes_plausible : ∀ n (A : Set ℝ), MeasurableSet A →
    ∫⁻ ω in socialBelief n ⁻¹' A, ENNReal.ofReal (plannerBelief n ω) ∂priorLaw m =
      ∫⁻ ω in socialBelief n ⁻¹' A, ENNReal.ofReal (socialBelief n ω) ∂priorLaw m

end SocialLearningInefficiency.Main


