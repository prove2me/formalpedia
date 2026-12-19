-- Prove2me | Definitions.hex_81.hex_ce.Def_SocialLearningInefficiency_Main_TransferScheme
-- name    : SocialLearningInefficiency_Main_TransferScheme
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:09.311357+00:00
-- url     : https://prove2.me/theorems/81ce0084-99f9-59f9-9662-b18bbab06e9a
-- title:
--   Social-belief-dependent action-contingent transfers
-- statement:
--   A transfer scheme is a measurable sequence of signed offers depending on the current social belief; the sign selects the subsidized action and every interior-belief offer has magnitude strictly below one.
-- source:
--   arXiv:2602.08812v2, Transfer scheme (§2.2), pp. 8-10 (PDF pp. 8-10)

import Mathlib

noncomputable section

namespace SocialLearningInefficiency.Main

/-- A social-belief-dependent signed action-contingent subsidy.
Positive offers subsidize `h`, negative offers subsidize `ℓ`. -/
structure TransferScheme where
  offer : ℕ → ℝ → ℝ
  measurable_offer : ∀ n, Measurable (offer n)
  interior_lt_one : ∀ n ν, 0 < ν → ν < 1 → |offer n ν| < 1

/-- The planner imposes no transfers. -/
def NoTransfers (τ : TransferScheme) : Prop :=
  ∀ n ν, τ.offer n ν = 0

end SocialLearningInefficiency.Main


