-- Prove2me | Definitions.hex_57.hex_80.Def_PosNegVotes_TaxRules
-- name    : PosNegVotes_TaxRules
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:52.858484+00:00
-- url     : https://prove2.me/theorems/5780b572-9c37-5b31-9e08-8ee157c457a8
-- title:
--   Tax-MES and Tax-Phragmén (opposition tax)
-- statement:
--   Let $C' = \{c : |A_c| > |D_c|\}$ and $p(c) = \frac{|A_c|}{|A_c| - |D_c|}$ for $c \in C'$; the ballots become $B'_i = (A_i, \emptyset)$.
--
--   **Tax-MES.** Every voter starts with budget $k/n$. In each round, a not-yet-elected candidate $c \in C'$ is $\rho$-affordable ($\rho > 0$) if $\sum_{i \in A_c}\min(b_i, \rho) = p(c)$; the candidate affordable for the least $\rho$ is elected (ties arbitrary) and each $i \in A_c$ pays $\min(b_i, \rho)$. The rule stops when no candidate is $\rho$-affordable for any $\rho$.
--
--   **Tax-Phragmén.** Phragmén's rule on $(C', V, k, B')$ with candidate costs $p(c)$: voters earn money continuously at rate $1$, but a voter's income stops at $k/n$ in total; a candidate is bought when its approvers' money reaches its price (their money is reset to $0$); the rule stops at $k$ candidates or when no further purchase is possible. Ties are broken arbitrarily.
--
--   **Formalization Note** Both rules are relations (every run is an outcome). Tax-Phragmén is a run of the purchase process with holders $A_c$, prices $p(c)$ and income $\tau \mapsto \min(\tau, k/n)$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §4.2, PDF p. 16; MES and Phragmén, §2, PDF p. 5

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election
import Definitions.hex_ed.hex_f1.Def_PosNegVotes_PurchaseProcess

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- `C' = {c ∈ C : |A_c| > |D_c|}`, the candidates with more supporters than opponents (§4.2,
PDF p. 16). -/
def taxCandidates : Finset C :=
  Finset.univ.filter (fun c => (E.disapprovers c).card < (E.approvers c).card)

/-- The price with opposition tax `p(c) = |A_c| / (|A_c| − |D_c|)` of a candidate `c ∈ C'`
(§4.2, PDF p. 16). -/
noncomputable def taxPrice (c : C) : ℝ :=
  ((E.approvers c).card : ℝ) / (((E.approvers c).card : ℝ) - ((E.disapprovers c).card : ℝ))

/-- Budgets in the run of Tax-MES that elects `x 0, x 1, …` at the values `ρ 0, ρ 1, …`: every
voter starts with `k/n`; when `x j` is elected at `ρ j`, every supporter `i ∈ A_{x j}` pays
`min(b_i, ρ j)` (§2, PDF p. 5). -/
noncomputable def mesBudget (x : ℕ → C) (ρ : ℕ → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => (E.k : ℝ) / (Fintype.card V : ℝ)
  | j + 1 => fun i =>
      if i ∈ E.approvers (x j) then mesBudget x ρ j i - min (mesBudget x ρ j i) (ρ j)
      else mesBudget x ρ j i

/-- Candidate `c` is `ρ`-affordable for the budgets `b` (MES, §2, PDF p. 5, with the candidate
cost `p(c)` of Tax-MES): `ρ > 0` and `∑_{i ∈ A_c} min(b_i, ρ) = p(c)`. -/
def MESAffordable (b : V → ℝ) (c : C) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∑ i ∈ E.approvers c, min (b i) ρ = E.taxPrice c

/-- `W` is **an outcome of Tax-MES** (§4.2, PDF p. 16): MES (§2, PDF p. 5) executed on
`(C', V, k, B')` with `B'_i = (A_i, ∅)`, budgets `k/n` and candidate costs `p(c)`. In each round
the not-yet-elected candidate of `C'` that is `ρ`-affordable for the least `ρ` is elected (ties
broken arbitrarily) and its supporters pay; the rule stops when no candidate is `ρ`-affordable
for any `ρ`. -/
def IsTaxMESOutcome (W : Finset C) : Prop :=
  ∃ (r : ℕ) (x : ℕ → C) (ρ : ℕ → ℝ),
    (∀ j < r, x j ∈ E.taxCandidates ∧ x j ∉ bought x j ∧
      E.MESAffordable (E.mesBudget x ρ j) (x j) (ρ j) ∧
      ∀ c ∈ E.taxCandidates, c ∉ bought x j → ∀ ρ', E.MESAffordable (E.mesBudget x ρ j) c ρ' →
        ρ j ≤ ρ') ∧
    (∀ c ∈ E.taxCandidates, c ∉ bought x r → ∀ ρ', ¬ E.MESAffordable (E.mesBudget x ρ r) c ρ') ∧
    W = bought x r

/-- Availability in Tax-Phragmén: a not-yet-elected candidate of `C'` while fewer than `k`
candidates are elected. -/
def taxPhragmenAvail (B : Finset C) (c : C) : Prop :=
  c ∈ E.taxCandidates ∧ c ∉ B ∧ B.card < E.k

/-- `W` is **an outcome of Tax-Phragmén** (§4.2, PDF p. 16): Phragmén's rule (§2, PDF p. 5) on
`(C', V, k, B')` with `B'_i = (A_i, ∅)` and candidate costs `p(c)`; voters earn money continuously
at rate `1`, but a voter's budget stops increasing once she has received `k/n` in total; a
candidate is bought when its supporters' money reaches its price (their money is reset to `0`);
the process stops at `k` candidates or when no further purchase is possible. Ties are broken
arbitrarily.

**Formalization Note** Encoded as a run of the purchase process (`IsPurchaseRun`) with holders
`A_c`, prices `p(c)` and cumulative income `τ ↦ min(τ, k/n)`. -/
def IsTaxPhragmenOutcome (W : Finset C) : Prop :=
  ∃ (r : ℕ) (x : ℕ → C) (t : ℕ → ℝ),
    IsPurchaseRun E.approvers E.taxPrice (fun τ => min τ ((E.k : ℝ) / (Fintype.card V : ℝ)))
      E.taxPhragmenAvail r x t ∧ W = bought x r

end Election

end PosNegVotes


