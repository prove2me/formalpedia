-- Prove2me | Definitions.hex_68.hex_6f.Def_BeyondLowerQuota_MES
-- name    : BeyondLowerQuota_MES
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:41.83899+00:00
-- url     : https://prove2.me/theorems/686f8149-1da3-5d2f-8cdf-61f40754aedc
-- title:
--   Definition 11 (Method of Equal Shares, completion) and profile-based selection of JUQ swaps
-- statement:
--   **Definition 11 (MES).** Start with $W_0=\emptyset$ and budgets $b(i)=k/n$. In each round consider $C_r$, the candidates $c\notin W_r$ with $\sum_{i\in N(c)}b_r(i)\ge1$; if it is empty, return $W_r$. Otherwise compute $\alpha(c)=\min\{\alpha\in\mathbb R:\sum_{i\in N(c)}\min(\alpha,b_r(i))=1\}$, select $c^*$ with minimal $\alpha(c^*)$, and set $b_{r+1}(i)=\max(0,b_r(i)-\alpha(c^*))$ for $i\in N(c^*)$ and $b_{r+1}(i)=b_r(i)$ otherwise. A committee selected by MES with a completion method is a size-$k$ superset of an MES outcome.
--
--   **Profile-based swap selection (Proposition 23).** The profile of $c\in W$ is the multiset $\{|A_i\cap W|\}_{i\in N(c)}$. A selection rule $\rho$ picks one profile from any nonempty finite set of profiles; a $\rho$-selected sequence of JUQ swaps removes, at each step, a candidate whose profile is the one $\rho$ picks among the profiles of the candidates that can currently be swapped out.
--
--   **Formalization Note** Ties in MES are broken arbitrarily (every run is an outcome). Completion is read as any extension of the MES outcome to exactly $k$ candidates, which is how the proof of Proposition 23 completes it.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Definition 11, printed pp. 26–27, PDF pp. 27–28; Proposition 23 and footnote 15, PDF p. 19

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

/-!
# The Method of Equal Shares and profile-based JUQ-swap selection
(arXiv:2606.19968v1, Definition 11, printed pp. 26–27, PDF pp. 27–28; Proposition 23 and
footnote 15, printed p. 18, PDF p. 19)
-/

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Election

variable (E : Election V C)

/-- `c ∈ C_r`: `c ∉ W_r` and its supporters can afford it, `∑_{i ∈ N(c)} b_r(i) ≥ 1`
(Definition 11, PDF p. 27). -/
def MESAffordable (W : Finset C) (b : V → ℝ) (c : C) : Prop :=
  c ∉ W ∧ 1 ≤ ∑ i ∈ E.supporters c, b i

/-- `α = α(c) = min {α ∈ ℝ | ∑_{i ∈ N(c)} min(α, b_r(i)) = 1}` (Definition 11, PDF p. 27). -/
def IsMESPrice (b : V → ℝ) (c : C) (α : ℝ) : Prop :=
  (∑ i ∈ E.supporters c, min α (b i)) = 1 ∧
    ∀ β : ℝ, (∑ i ∈ E.supporters c, min β (b i)) = 1 → α ≤ β

/-- One round of **MES** (Definition 11, PDF pp. 27–28): select a candidate `c* ∈ C_r` with minimal
`α(c*)`, add it to the committee, and set `b_{r+1}(i) = max(0, b_r(i) − α(c*))` for
`i ∈ N(c*)` and `b_{r+1}(i) = b_r(i)` otherwise. -/
def MESStep (W : Finset C) (b : V → ℝ) (W' : Finset C) (b' : V → ℝ) : Prop :=
  ∃ c α, E.MESAffordable W b c ∧ E.IsMESPrice b c α ∧
    (∀ c' α', E.MESAffordable W b c' → E.IsMESPrice b c' α' → α ≤ α') ∧
    W' = insert c W ∧ b' = fun i => if i ∈ E.supporters c then max 0 (b i - α) else b i

/-- The outcomes of the **Method of Equal Shares** (Definition 11, PDF pp. 27–28): start with
`W_0 = ∅` and budgets `k/n`, apply `MESStep` while `C_r` is nonempty, and return `W_r` once `C_r`
is empty. Ties in the minimal `α` are broken arbitrarily. -/
def MESOutcome (W : Finset C) : Prop :=
  ∃ (Ws : ℕ → Finset C) (bs : ℕ → V → ℝ) (r : ℕ),
    Ws 0 = ∅ ∧ bs 0 = (fun _ => (E.k : ℝ) / (Fintype.card V : ℝ)) ∧
    (∀ t < r, E.MESStep (Ws t) (bs t) (Ws (t + 1)) (bs (t + 1))) ∧
    (∀ c, ¬ E.MESAffordable (Ws r) (bs r) c) ∧ W = Ws r

/-- A committee selected by **MES with a completion method** (Definition 11, PDF p. 28: MES may
stop with fewer than `k` candidates and is then extended to size exactly `k`): a size-`k`
superset of an MES outcome. Every completion method yields such a committee. -/
def IsMESCompletion (W : Finset C) : Prop :=
  ∃ W₀, E.MESOutcome W₀ ∧ W₀ ⊆ W ∧ W.card = E.k

/-- The **profile of a candidate's supporter satisfactions**, the multiset
`{|A_i ∩ W|}_{i ∈ N(c)}` (footnote 15, PDF p. 19). -/
def satProfile (W : Finset C) (c : C) : Multiset ℕ := (E.supporters c).val.map (E.sat W)

open Classical in
/-- The profiles of the candidates `c ∈ W` that can be removed by some JUQ swap of `W`. -/
noncomputable def juqSwapProfiles (W : Finset C) : Finset (Multiset ℕ) :=
  (W.filter (fun c => ∃ d N', E.IsJUQWitness W c d N')).image (E.satProfile W)

/-- A sequence `W_0, …, W_r` of JUQ swaps **selected by the profile rule `ρ`**: at every step the
rule `ρ` sees only the satisfaction profiles of the candidates that can currently be swapped out
and names one of them; the swap performed removes a candidate with that profile (Proposition 23,
PDF p. 19, and its proof, PDF p. 30). -/
def IsProfileSelectedJUQRun (ρ : Finset (Multiset ℕ) → Multiset ℕ) (Ws : ℕ → Finset C)
    (r : ℕ) : Prop :=
  ∀ t < r, ∃ c d N', E.IsJUQWitness (Ws t) c d N' ∧
    E.satProfile (Ws t) c = ρ (E.juqSwapProfiles (Ws t)) ∧ Ws (t + 1) = (insert d (Ws t)).erase c

end Election

/-- A **profile-based swap-selection rule**: from a nonempty finite set of satisfaction profiles it
selects one of them. -/
def IsProfileSelector (ρ : Finset (Multiset ℕ) → Multiset ℕ) : Prop :=
  ∀ S : Finset (Multiset ℕ), S.Nonempty → ρ S ∈ S

end BeyondLowerQuota


