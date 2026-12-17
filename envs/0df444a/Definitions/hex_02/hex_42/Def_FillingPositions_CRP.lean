-- Prove2me | Definitions.hex_02.hex_42.Def_FillingPositions_CRP
-- name    : FillingPositions_CRP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:33.547721+00:00
-- url     : https://prove2.me/theorems/02424db3-420e-5284-9fc7-85bb14154392
-- title:
--   The capped random priority mechanism CRP(s) (Definition 2)
-- statement:
--   In **CRP($s$)** every agent draws a lottery number uniformly from $[0,1]$ (a mass $D f(\theta_i)$ of agents of type $\theta_i$). Initially the quota of $x_k$ is $s_k$ and all positions are available ($\hat X=X$). At step $m$:
--
--   1. for each $x\in\hat X$, $t^*_x(m)$ is the threshold at which the remaining quota of $x$ equals the measure of unassigned agents whose favourite remaining position is $x$, who weakly prefer $x$ to their outside option, and whose lottery number is below it; $t^*_x(m)=1$ if there is none;
--   2. $t^*(m)=\min_{x\in\hat X}t^*_x(m)$;
--   3. every unassigned agent with lottery number below $t^*(m)$ is assigned his preferred option among the remaining positions and his outside option;
--   4. quotas are reduced by the assigned masses and positions with quota $0$ leave $\hat X$.
--
--   The **probability that type $\theta_i$ receives $x_k$** is the Lebesgue measure of the lottery numbers in $[0,1]$ with which a type-$\theta_i$ agent ends at $x_k$.
--
--   **Formalization Note** With the model's vertical preferences the favourite remaining position is the best available one, and type $\theta_i$ weakly prefers $x$ to his outside option iff $\theta_i\le x$ (ties accept). Unassigned agents at a step are those with numbers at least the previous threshold. $t^*_x(m)$ is the least such value in $[t^*(m-1),1]$: for a position with quota $0$ this is $t^*(m-1)$, so it is removed without assigning anyone. The step is iterated indefinitely; once the threshold is $1$ nothing changes.
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Definition 2, pp. 48–49

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model

namespace FillingPositions

/-!
# The capped random priority mechanism `CRP(s)` (Definition 2)

Honarvar, Krysta and Tang, *Filling Positions Without Transfers*, arXiv:2602.10428v1,
Definition 2, pp. 48–49.

Each agent draws a lottery number uniformly from `[0, 1]`; there is a mass `D f(θ_i)` of agents of
type `θ_i`. The initial quota of `x_k` is `s_k` and the set of available positions is `X̂ = X`.
At step `m`, for each `x ∈ X̂`, the threshold `t*_x(m)` is the value at which the remaining quota
of `x` equals the measure of (not yet assigned) agents whose favourite remaining position is `x`,
who prefer `x` to their outside option, and whose lottery number is below `t*_x(m)`;
`t*_x(m) := 1` if there is no such value. With `t*(m) = min_{x ∈ X̂} t*_x(m)`, every unassigned
agent with lottery number below `t*(m)` is assigned to his preferred option among the remaining
positions and his outside option; assigned agents are removed, quotas are reduced by the assigned
masses, positions with remaining quota `0` are removed from `X̂`, and the next step follows.

**Formalization Note.**
* Preferences are those of the model (p. 7): every agent ranks positions by quality, and type
  `θ_i` weakly prefers `x_k` to his outside option iff `θ_i ≤ x_k` (ties accept). So every
  agent's favourite remaining position is the best available one, `X̂.max'` (p. 49), and the
  agents counted for `x` are those of types `θ_i ≤ x` when `x` is that favourite (no agent
  otherwise). An agent with `θ_i > max X̂` takes his outside option when his number is reached.
* Since each step assigns every unassigned agent whose number is below the step threshold, the
  unassigned agents at a step are exactly those with lottery number `≥ tprev`, the previous
  threshold (`0` initially). The measure of the counted agents with number `< t` is
  `Σ_i D f(θ_i) · λ([0,1] ∩ [tprev, t))`, `λ` Lebesgue measure.
* `t*_x(m)` is the least `t ∈ [tprev, 1]` at which this measure equals the remaining quota of `x`
  (for a position with positive quota that is someone's favourite it is unique; for a position
  with quota `0` it is `tprev`, so such a position is removed without assigning anyone);
  `t*(m) := 1` if `X̂ = ∅` (everyone remaining takes the outside option).
* The procedure is iterated indefinitely; once the threshold reaches `1` it stays there and
  nothing further is assigned (the paper stops there).
* "The probability that an agent with outside option `θ_i` receives position `x_k`" is the
  Lebesgue measure of the lottery numbers `ℓ ∈ [0,1]` with which a type-`θ_i` agent is assigned
  `x_k` (`crpProb`).
-/

open Finset MeasureTheory Classical

/-- The state of `CRP(s)` before a step: the previous threshold `tprev` (all agents with lottery
number below it are assigned), the remaining quotas, and the set `X̂` of available positions. -/
structure CRPState (N : ℕ) where
  /-- previous threshold `t*(m−1)` (`0` before the first step) -/
  tprev : ℝ
  /-- remaining quota of each position -/
  quota : Fin N → ℝ
  /-- available positions `X̂` -/
  avail : Finset (Fin N)

/-- The measure of unassigned agents whose favourite remaining position is `x`, who weakly
prefer `x` to their outside option (`θ_i ≤ x`), and whose lottery number is below `t`. -/
noncomputable def crpDemand {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (st : CRPState N) (x : Fin N)
    (t : ℝ) : ℝ :=
  ∑ i : Fin N,
    if (∃ h : st.avail.Nonempty, st.avail.max' h = x) ∧ i ≤ x then
      D * f i * (volume (Set.Icc (0 : ℝ) 1 ∩ Set.Ico st.tprev t)).toReal
    else 0

/-- The position threshold `t*_x(m)`: the least `t ∈ [tprev, 1]` at which `crpDemand` equals the
remaining quota of `x`, and `1` if there is none. -/
noncomputable def crpThreshold {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (st : CRPState N) (x : Fin N) :
    ℝ :=
  if {t : ℝ | st.tprev ≤ t ∧ t ≤ 1 ∧ crpDemand f D st x t = st.quota x}.Nonempty then
    sInf {t : ℝ | st.tprev ≤ t ∧ t ≤ 1 ∧ crpDemand f D st x t = st.quota x}
  else 1

/-- The step threshold `t*(m) = min_{x ∈ X̂} t*_x(m)` (`1` if `X̂ = ∅`). -/
noncomputable def crpStepThreshold {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (st : CRPState N) : ℝ :=
  if h : st.avail.Nonempty then st.avail.inf' h (crpThreshold f D st) else 1

/-- One step of `CRP(s)`: assign the unassigned agents with numbers below `t*(m)`, reduce each
quota by the mass assigned to it, and remove the positions whose remaining quota is `0`. -/
noncomputable def crpStep {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (st : CRPState N) : CRPState N where
  tprev := crpStepThreshold f D st
  quota := fun x => st.quota x - crpDemand f D st x (crpStepThreshold f D st)
  avail := st.avail.filter
    (fun x => st.quota x - crpDemand f D st x (crpStepThreshold f D st) ≠ 0)

/-- The initial state of `CRP(s)`: threshold `0`, quotas `s`, all positions available. -/
def crpInit {N : ℕ} (s : Fin N → ℝ) : CRPState N where
  tprev := 0
  quota := s
  avail := univ

/-- The state of `CRP(s)` after `m` steps. -/
noncomputable def crpState {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (s : Fin N → ℝ) (m : ℕ) :
    CRPState N :=
  (crpStep f D)^[m] (crpInit s)

/-- In `CRP(s)`, the type-`θ_i` agent with lottery number `ℓ` is assigned position `x_k`: at some
step `m + 1` his number lies in `[t*(m), t*(m+1))`, the favourite remaining position is `x_k`,
and `θ_i ≤ x_k`. -/
def crpReceives {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (s : Fin N → ℝ) (i k : Fin N) (ℓ : ℝ) : Prop :=
  ∃ m : ℕ, (crpState f D s m).tprev ≤ ℓ ∧ ℓ < (crpState f D s (m + 1)).tprev ∧
    (∃ h : (crpState f D s m).avail.Nonempty, (crpState f D s m).avail.max' h = k) ∧ i ≤ k

/-- The probability that an agent with outside option `θ_i` receives position `x_k` in
`CRP(s)`: the Lebesgue measure of the lottery numbers in `[0,1]` with which he receives it. -/
noncomputable def crpProb {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (s : Fin N → ℝ) (i k : Fin N) : ℝ :=
  (volume {ℓ : ℝ | ℓ ∈ Set.Icc (0 : ℝ) 1 ∧ crpReceives f D s i k ℓ}).toReal

end FillingPositions


