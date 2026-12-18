-- Prove2me | Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems
-- name    : AutobidInapprox_SeqProblems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:16.761504+00:00
-- url     : https://prove2.me/theorems/e4cbf5bc-e03a-5f7f-ac8e-603179bc5b02
-- title:
--   Hardness of approximating the best learning sequence
-- statement:
--   **SeqRevenueHard**($\rho$, $\beta$): there is $s>0$ such that it is NP-hard to distinguish valid plain codes $c$ that, for every $T\ge1$, have a second-price sequence with the fixed slack $\beta$ (Definition 4.1) and average revenue $\ge\max(1,\rho)s$, from valid codes in which every such sequence of every length has average revenue $<s$. **SeqWelfareHard**($\rho,\alpha,\beta,\mu$): the same with $(\alpha,\beta,\mu)$-approximate responsive learning sequences (Definition 4.7) and average welfare.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorems 4.5 and 4.9, pp. 20, 22 (PDF 22, 24)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **"Computing a second-price sequence satisfying the `β`-approximate time-average RoS constraints
whose revenue approximates the optimal one within `ρ` is NP-hard"** (Theorem 4.5,
arXiv:2602.09110v1, p. 20), on plain instances, for the fixed slack `β`. Gap reading:
there is a threshold `s > 0` such that it is NP-hard to distinguish instances that, for every number
of rounds `T ≥ 1`, have such a sequence with average revenue at least `max(1, ρ)·s` from instances in
which every such sequence, of any length, has average revenue below `s`. -/
def SeqRevenueHard (ρ β : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ PromiseNPHard
    {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∀ T : ℕ, 1 ≤ T →
      ∃ m x, c.inst.IsSecondPriceSeq T β m x ∧ max 1 ρ * s ≤ c.inst.seqRevenue T m x}
    {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∀ (T : ℕ) m x,
      c.inst.IsSecondPriceSeq T β m x → c.inst.seqRevenue T m x < s}

/-- **"Computing an `(α, β, μ)`-approximate responsive learning sequence whose welfare approximates
the optimal one within `ρ` is NP-hard"** (Theorem 4.9, p. 22), on plain instances, for the fixed
slack `β`. Gap reading as in `SeqRevenueHard`, with responsive learning sequences
(Definition 4.7) and average welfare. -/
def SeqWelfareHard (ρ α β μ : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ PromiseNPHard
    {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∀ T : ℕ, 1 ≤ T →
      ∃ m x, c.inst.IsResponsive T α β μ m x ∧ max 1 ρ * s ≤ c.inst.seqWelfare T x}
    {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∀ (T : ℕ) m x,
      c.inst.IsResponsive T α β μ m x → c.inst.seqWelfare T x < s}

end AutobidInapprox


