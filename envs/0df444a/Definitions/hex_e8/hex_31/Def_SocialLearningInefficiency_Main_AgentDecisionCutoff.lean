-- Prove2me | Definitions.hex_e8.hex_31.Def_SocialLearningInefficiency_Main_AgentDecisionCutoff
-- name    : SocialLearningInefficiency_Main_AgentDecisionCutoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:30:58.474452+00:00
-- url     : https://prove2.me/theorems/e831ada9-5a6d-5b1e-b32d-cead2901ab48
-- title:
--   Endogenous private-belief decision cutoff
-- statement:
--   Equation (3) gives the exact private-belief cutoff induced by a social belief and signed transfer. The high action is taken at equality; the pre-signal action uses private belief 1/2.
-- source:
--   arXiv:2602.08812v2, Agent decision and private-belief cutoff, pp. 9-13 (PDF pp. 9-13)

import Definitions.hex_5d.hex_ca.Def_SocialLearningInefficiency_Main_DisclosurePolicy
import Definitions.hex_81.hex_ce.Def_SocialLearningInefficiency_Main_TransferScheme

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Equation (3): the private-belief cutoff implementing the posterior decision rule. -/
def privateBeliefCutoff (ν τ : ℝ) : ℝ :=
  ((1 - ν) * (1 - τ)) / (ν * (1 + τ) + (1 - ν) * (1 - τ))

/-- The cutoff faced along a disclosure and transfer process. -/
def realizedCutoff {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    (p : DisclosurePolicy m) (τ : TransferScheme) (n : ℕ) (ω : Ω) : ℝ :=
  privateBeliefCutoff (p.socialBelief n ω) (τ.offer n (p.socialBelief n ω))

/-- The action based only on social information and the transfer, before the private signal.
Equality selects the high action, as in the paper. -/
def preSignalAction {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    (p : DisclosurePolicy m) (τ : TransferScheme) (n : ℕ) (ω : Ω) : BinaryAction :=
  decide ((1 / 2 : ℝ) ≥ realizedCutoff p τ n ω)

end SocialLearningInefficiency.Main


