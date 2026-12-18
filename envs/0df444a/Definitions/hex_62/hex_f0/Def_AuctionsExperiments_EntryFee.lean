-- Prove2me | Definitions.hex_62.hex_f0.Def_AuctionsExperiments_EntryFee
-- name    : AuctionsExperiments_EntryFee
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:03.273276+00:00
-- url     : https://prove2.me/theorems/62f0bcf5-5cb0-5a82-959d-0bda1e58314f
-- title:
--   Online Appendix C, p. 5 (PDF 50) — auctions with an entry fee and their symmetric monotone cutoff equilibria
-- statement:
--   The standard auction $\psi$ with entry fee $p$: entry and bid are chosen simultaneously (in Lean an action is a real number, negative meaning "stay out"); nonparticipants' bids are recorded as $0$; every participant pays $p$, the participant of rank $\ell$ in the recorded bids pays $\psi_\ell$ of the recorded bids, and the good goes to the highest-ranked bidder if she participates. A symmetric monotone cutoff equilibrium: at each state $\theta$ there is a cutoff $c_\theta<\overline v_\theta$ such that types below it stay out and types $v\ge c_\theta$ participate with a bid that is continuous and strictly increasing in $v$, and every type's action is a best response among all actions. $G^{\psi,p}_\theta$ is the law of the recorded bid.
-- source:
--   arXiv:2609.21168v1, Online Appendix C, p. 5 (PDF 50)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

namespace AuctionsExperiments

/-! Entry fees (Online Appendix C, p. 5 = PDF 50, of arXiv:2609.21168v1). An action is a real
number: a negative action means "do not participate", a nonnegative action `x` means
"participate and bid `x`". -/

/-- The bids recorded by the auction: nonparticipants' bids are recorded as `0`. -/
def recordedBids {n : ℕ} (b : Fin n → ℝ) : Fin n → ℝ := fun j => max (b j) 0

/-- The standard auction `ψ` with entry fee `p` (Online Appendix p. 5): every participant pays
`p`; the good goes to the highest-ranked bidder (in the recorded bids) if she participates; the
participant of rank `ℓ` in the recorded bids also pays `ψ_ℓ` of the recorded bids;
nonparticipants pay nothing. -/
def entryMech {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) (p : ℝ) : Mechanism n where
  wins b i := 0 ≤ b i ∧ (tb.rank (recordedBids b) i).val = 0
  pay b i := if 0 ≤ b i then p + ψ (tb.rank (recordedBids b) i) (recordedBids b) else 0

/-- A symmetric monotone cutoff equilibrium `(β θ)` of `ψ` with entry fee `p` (Online Appendix
p. 5): at each state `θ ∈ Θ` there is a cutoff `c < v_high θ` such that the types `v < c` do not
participate (`β θ v < 0`), the types `v ≥ c` participate and bid `β θ v ≥ 0`, continuous and
strictly increasing in `v ≥ c`, and every type's action is a best response among all actions
(stay out, or participate with any bid). The cutoff is the lowest participating type. -/
def IsEntryEq (E : ValueFamily) (n : ℕ) (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n)
    (p : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, ∃ c : ℝ, c < E.vhi θ ∧
    (∀ v ∈ E.I θ, v < c → β θ v < 0) ∧ (∀ v ∈ E.I θ, c ≤ v → 0 ≤ β θ v) ∧
    ContinuousOn (β θ) (E.I θ ∩ Ici c) ∧ StrictMonoOn (β θ) (E.I θ ∩ Ici c) ∧
    ∀ i : Fin n, ∀ v ∈ E.I θ, IsBestResponse (entryMech ψ tb p) privateVal
      (iidGiven (E.valueLaw θ) i v) (β θ) i (β θ v) univ

/-- The equilibrium bid distribution `G^{ψ,p}_θ` with entry fee `p`: the law of the recorded bid
`max (β θ v) 0` (nonparticipants' bids recorded as `0`), `v ∼ F_θ`. -/
def entryBidLaw (E : ValueFamily) (β : ℝ → ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  (E.valueLaw θ).map (fun v => max (β θ v) 0)

end AuctionsExperiments


