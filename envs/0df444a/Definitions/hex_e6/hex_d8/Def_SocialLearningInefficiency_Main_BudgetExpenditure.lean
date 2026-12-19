-- Prove2me | Definitions.hex_e6.hex_d8.Def_SocialLearningInefficiency_Main_BudgetExpenditure
-- name    : SocialLearningInefficiency_Main_BudgetExpenditure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:46:31.987656+00:00
-- url     : https://prove2.me/theorems/e6d8b2c9-b15c-5294-8ecf-04b937477cf4
-- title:
--   Offered-transfer budget, realized expenditure, and transfer limsup
-- statement:
--   Budget is the extended nonnegative sum of expected offered magnitudes; expenditure is the separate sum of expected action-contingent payments actually made.
-- source:
--   arXiv:2602.08812v2, Budget and expenditure (§2.2), p. 9 (PDF p. 9)

import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SocialLearningInefficiency.Main

/-- The magnitude offered to the current agent. -/
def offeredMagnitude {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    (p : DisclosurePolicy m) (τ : TransferScheme) (n : ℕ) (ω : Ω) : ℝ :=
  |τ.offer n (p.socialBelief n ω)|

/-- The nonnegative transfer actually paid: the offer magnitude only when the subsidized
action is chosen. -/
def paidTransfer {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω}
    {p : DisclosurePolicy m} {τ : TransferScheme} (r : Process m p τ)
    (n : ℕ) (ω : Ω) : ℝ :=
  let x := τ.offer n (p.socialBelief n ω)
  if (0 < x ∧ r.action n ω = true) ∨ (x < 0 ∧ r.action n ω = false) then |x| else 0

/-- `B(τ)`: expected total offered magnitude, as an extended nonnegative real. -/
def budget {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω)
    (p : DisclosurePolicy m) (τ : TransferScheme) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (offeredMagnitude p τ n ω) ∂priorLaw m

/-- `E(τ)`: expected total realized payment, distinct from the offered budget. -/
def expenditure {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω)
    {p : DisclosurePolicy m} {τ : TransferScheme} (r : Process m p τ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (paidTransfer r n ω) ∂priorLaw m

/-- A finite real sequence has limsup `L`: it is eventually below every `L+ε` and exceeds
every `L-ε` arbitrarily far out. -/
def HasLimsupAtTop (u : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, u n < L + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, L - ε < u n)

/-- Almost-sure equality `limsup |τ_n(ν_n)| = 1`. -/
def AlmostSureMaximalOffers {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω)
    (p : DisclosurePolicy m) (τ : TransferScheme) : Prop :=
  ∀ᵐ ω ∂priorLaw m,
    HasLimsupAtTop (fun n => offeredMagnitude p τ n ω) 1

end SocialLearningInefficiency.Main


