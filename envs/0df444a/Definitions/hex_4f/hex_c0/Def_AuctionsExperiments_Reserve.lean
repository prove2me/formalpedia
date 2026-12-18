-- Prove2me | Definitions.hex_4f.hex_c0.Def_AuctionsExperiments_Reserve
-- name    : AuctionsExperiments_Reserve
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:54.165067+00:00
-- url     : https://prove2.me/theorems/4fc00961-623d-5ca8-a2b0-af61cc4cac54
-- title:
--   Section 4.2, p. 22 — auctions with a reserve price and their symmetric monotone equilibria
-- statement:
--   The standard auction $\psi$ with reserve price $r$: the highest-ranked bidder wins if and only if $b_{(1)}\ge r$ and then pays $\max\{r,\psi_1(b)\}$; every other bidder (including a highest-ranked bidder who does not win) pays $\psi_\ell(b)$ according to her rank. A symmetric monotone equilibrium with reserve $r$: at each state, $b_\theta:I_\theta\to[r,\infty)\cup\{0\}$ is $0$ on types $v<r$ (no participation), continuous and strictly increasing on types $v\ge r$, $b_\theta(r)=r$ when $r\in I_\theta$, and every type's bid is a best response among all bids in $\mathbb R_+$.
-- source:
--   arXiv:2609.21168v1, Section 4.2, p. 22

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

namespace AuctionsExperiments

/-! Auctions with a reserve price (Section 4.2, pp. 22-23, of arXiv:2609.21168v1). -/

/-- The standard auction `ψ` with reserve price `r` and tie-breaking rule `tb` (p. 22): the
highest-ranked bidder wins the good if and only if `b_(1) ≥ r`, and then pays
`max{r, ψ_1(b)}`; every other bidder (including a highest-ranked bidder who does not win) pays
`ψ_ℓ(b)` according to her rank `ℓ`. -/
def reserveMech {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) (r : ℝ) : Mechanism n where
  wins b i := (tb.rank b i).val = 0 ∧ r ≤ orderStat b 1
  pay b i := if (tb.rank b i).val = 0 ∧ r ≤ orderStat b 1 then max r (ψ (tb.rank b i) b)
    else ψ (tb.rank b i) b

/-- A symmetric monotone equilibrium `(β θ)` of `ψ` with reserve price `r` (p. 22): at each
state `θ ∈ Θ`, `β θ` maps `I_θ` into `[r, ∞) ∪ {0}`, is `0` (no participation) on types `v < r`,
is continuous and strictly increasing on the types `v ≥ r`, satisfies `β θ r = r` (when
`r ∈ I_θ`), and bidding `β θ v` is a best response among all bids in `ℝ_+` for every bidder and
type `v ∈ I_θ`. -/
def IsReserveEq (E : ValueFamily) (n : ℕ) (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n)
    (r : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ,
    (∀ v ∈ E.I θ, v < r → β θ v = 0) ∧ (∀ v ∈ E.I θ, r ≤ v → r ≤ β θ v) ∧
    ContinuousOn (β θ) (E.I θ ∩ Ici r) ∧ StrictMonoOn (β θ) (E.I θ ∩ Ici r) ∧
    (r ∈ E.I θ → β θ r = r) ∧
    ∀ i : Fin n, ∀ v ∈ E.I θ, IsBestResponse (reserveMech ψ tb r) privateVal
      (iidGiven (E.valueLaw θ) i v) (β θ) i (β θ v) (Ici 0)

end AuctionsExperiments


