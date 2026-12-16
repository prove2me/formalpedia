-- Prove2me | Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
-- name    : perishable_inventory_onhand
-- status  : Definition
-- author  : @Ming Hu
-- created : 2026-12-13T21:49:40.029453+00:00
-- url     : https://prove2.me/theorems/66498355-465d-58e1-939d-593f4bdf6d8f
-- title:
--   Choosing among targets using the on-hand count (Proposition 5)
-- statement:
--   This file defines the objects of Section 4.5 and Proposition 5 of the source paper, on top of `perishable_inventory_costs`: a score that compares targets at a given on-hand count, equally spaced preset targets, the count-based rule $\pi_K$, the rule $\pi_\infty$, and the stock of a store whose target is a function of the on-hand count.
--
--   **Score (eq. (16)).** For i.i.d. daily demands $D_1,D_2,\dots$ with law $\mu$, an on-hand count $x$ and a target $r$, `onHandScore S m h p w x r` is
--
--   $$L_x(r)=g(r)+w\,\mathbb E(r-T_x)^+,\qquad T_x=D_m+\max\{x,D_{1:m-1}\},$$
--
--   where $g(r)=h\,\mathbb E(r-D)^++p\,\mathbb E(D-r)^+$ and $D_{1:m-1}=D_1+\dots+D_{m-1}$. The expectation is computed from the first $m$ demands of the demand environment $S$, and its value depends only on $\mu$.
--
--   **Preset targets.** `countLevel s Δ K j` is $r_j=s+2j\Delta/(2K-1)$. With $s=s_*$ the levels $r_0,\dots,r_{K-1}$ are the $K$ equally spaced targets of the paper, starting at $s_*$.
--
--   **Count-based rule $\pi_K$.** For $1\le j\le K-1$ let $t_j=\inf\{x\ge0:L_x(r_j)<L_x(r_{j-1})\}$, with $t_j=\infty$ if the set is empty. `countRule S m h p w s Δ K x` is $r_j$, where $j$ is the number of the cutoffs $t_1,\dots,t_{K-1}$ that $x$ strictly exceeds. Since $x>t_j$ exactly when some $y\in[0,x)$ has $L_y(r_j)<L_y(r_{j-1})$, the definition counts these indices directly. At a tie the lower target is kept, and for $K=1$ the rule always returns $r_0$.
--
--   **Rule $\pi_\infty$.** `argminRule S m h p w s z x` is the smallest minimizer of $r\mapsto L_x(r)$ over $[s,z]$, taken as the infimum of the set of minimizers. With $s=s_*$ and $z=z^*$ this is the rule of Proposition 5.
--
--   **Store run by a rule.** For a rule $\rho:\mathbb R\to\mathbb R$ and demands $d_0,d_1,\dots$, `onHandState m ρ d t` is the stock by remaining life at the start of period $t$ when the store starts empty, orders up to $\rho(x_t)$ in each period, where $x_t$ is the total stock on hand before ordering, and serves demand oldest first with the FIFO dynamics `postOrder` and `ageStock` of `perishable_inventory_dynamics`. `onHandTarget m ρ d t` is the target $\rho(x_t)$ requested in period $t$. It depends only on $d_0,\dots,d_{t-1}$.
--
--   These objects state Proposition 5 (`PerishableInventory.onhand_count_savings`), which bounds how much a retailer saves over the best base stock by choosing its target from the on-hand count alone.
--
--   **Formalization Note** Periods and demands are numbered from $0$, so $D_{1:m-1}$ is $D_0+\dots+D_{m-2}$ and $D_m$ is $D_{m-1}$ in the Lean code. Expectations are Bochner integrals, which are finite when demand has a finite mean.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.5 (Choosing Among Targets Using On-Hand Inventory): eq. (16), the preset targets r_j, the inventory cutoffs and the count-based rule pi_K, and the rule pi_infinity of Proposition 5 (Savings from Using the On-Hand Count), p. 20; Online Appendix B.7, pp. ec23-ec27.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

/-! # Choosing among targets using the on-hand count

Source: M. Hu (2026), "A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory
Systems", Section 4.5 (Choosing Among Targets Using On-Hand Inventory): the score of eq. (15),
the preset targets `r_j`, the count-based rule `π_K` with its cutoffs `t_j`, and the rule `π_∞`
of Proposition 5; Online Appendix B.7. -/

/-- Score `L_x(r) = g(r) + w E(r - T_x)⁺` of target `r` at on-hand inventory `x` (eq. (15)),
with `T_x = D_m + max {x, D_1 + ⋯ + D_{m-1}}` for i.i.d. daily demands with law `μ`, computed
from the demands `D 0, …, D (m - 1)` of a demand environment `S` (its value does not depend on
the environment). -/
noncomputable def onHandScore {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w x r : ℝ) : ℝ :=
  mismatch μ h p r + w * ∫ ω, max 0 (r - (S.D (m - 1) ω +
    max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P

/-- The `j`-th of `K` equally spaced preset targets `r_j = s + 2 j Δ / (2K - 1)`. -/
noncomputable def countLevel (s Δ : ℝ) (K j : ℕ) : ℝ :=
  s + 2 * (j : ℝ) * Δ / (2 * (K : ℝ) - 1)

open Classical in
/-- Target of the count-based rule `π_K` at on-hand inventory `x`: `r_j`, where `j` is the
number of cutoffs `t_i = inf {y ≥ 0 : L_y(r_i) < L_y(r_{i-1})}`, `1 ≤ i ≤ K - 1`, that `x`
strictly exceeds (taking `t_i = ∞` if the set is empty). The inventory `x` exceeds `t_i` exactly
when some `y` with `0 ≤ y < x` has `L_y(r_i) < L_y(r_{i-1})`. -/
noncomputable def countRule {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s Δ : ℝ) (K : ℕ)
    (x : ℝ) : ℝ :=
  countLevel s Δ K ((Finset.Icc 1 (K - 1)).filter (fun i => ∃ y ∈ Set.Ico 0 x,
    onHandScore S m h p w y (countLevel s Δ K i) <
      onHandScore S m h p w y (countLevel s Δ K (i - 1)))).card

/-- Target of the rule `π_∞` at on-hand inventory `x`: the smallest minimizer of the score
`L_x` over all targets in `[s, z]`. -/
noncomputable def argminRule {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s z x : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Icc s z ∧
    ∀ r' ∈ Set.Icc s z, onHandScore S m h p w x r ≤ onHandScore S m h p w x r'}

/-- Pre-order stock by remaining life at the start of period `t` under a rule that chooses
the target `rule x` from the on-hand inventory `x` (the total pre-order stock), starting from an
empty store and serving the demands `d` oldest first. -/
noncomputable def onHandState (m : ℕ) (rule : ℝ → ℝ) (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => ageStock m (postOrder m (onHandState m rule d t)
      (rule (∑ k ∈ Finset.range m, onHandState m rule d t k))) (d t)

/-- Target requested in period `t` by a rule that chooses the target from the on-hand
inventory. -/
noncomputable def onHandTarget (m : ℕ) (rule : ℝ → ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  rule (∑ k ∈ Finset.range m, onHandState m rule d t k)

end PerishableInventory


