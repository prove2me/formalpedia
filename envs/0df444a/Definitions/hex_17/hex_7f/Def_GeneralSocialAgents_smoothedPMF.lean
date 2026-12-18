-- Prove2me | Definitions.hex_17.hex_7f.Def_GeneralSocialAgents_smoothedPMF
-- name    : GeneralSocialAgents_smoothedPMF
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:07.792481+00:00
-- url     : https://prove2.me/theorems/177fc235-84b7-54e5-8369-fe6e8c39aeba
-- title:
--   ε-smoothing of a predictive distribution (§4.5)
-- statement:
--   For $\varepsilon\in[0,1]$, a nonempty finite set $F$ of $K=|F|$ feasible actions and a pmf $p$, the $\varepsilon$-smoothed pmf follows $p$ with probability $1-\varepsilon$ and chooses uniformly from $F$ with probability $\varepsilon$: its mass at $y$ is $(1-\varepsilon)p(y)+\varepsilon/K$ for $y\in F$ and $(1-\varepsilon)p(y)$ for $y\notin F$.
--
--   Differences from the source:
--   - generalization: P̃θ(y|s) = (1−ε)P̂θ(y|s) + ε/K_s for predictive distributions on the K_s feasible actions → the same mixture for an arbitrary pmf that may put mass off F_s, with mass (1−ε)P̂θ(y|s) off F_s; reason: it specializes to the printed distribution, where the predictive pmf is supported on the feasible actions
-- source:
--   arXiv:2508.17407v5, §4.5, p. 32 (PDF 33)

import Mathlib

/-!
# General Social Agents (arXiv:2508.17407v5): ε-smoothing (§4.5, p. 32, PDF 33)

"Players are assumed to follow the equilibrium strategy with probability `1 − ε` and choose
uniformly at random the remaining `ε` of the time. Mathematically, this is:
`P̃_θ(y | s) = (1 − ε) P̂_θ(y | s) + ε/K_s`, where `K_s` is the number of feasible actions in
game `s`."
-/

namespace GeneralSocialAgents

open scoped ENNReal NNReal

variable {Y : Type*}

/-- The coin of the smoothing: `true` (play uniformly at random) with probability `ε`, `false`
(follow the model) with probability `1 − ε`. -/
noncomputable def smoothingCoin (ε : ℝ≥0) (hε : ε ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (ε : ℝ≥0∞) (1 - (ε : ℝ≥0∞))) (by
    have h : (ε : ℝ≥0∞) ≤ 1 := by exact_mod_cast hε
    simp only [Fintype.sum_bool, cond_true, cond_false]
    exact add_tsub_cancel_of_le h)

/-- The ε-smoothed predictive pmf: with probability `1 − ε` draw from `p`, with probability `ε`
draw uniformly from the nonempty finite feasible set `F` (of size `K = F.card`). Its mass at `y`
is `(1 − ε) p(y) + ε/K` for `y ∈ F` and `(1 − ε) p(y)` for `y ∉ F` (so `0` off `F` when `p` is
supported on the feasible actions, as in the paper). -/
noncomputable def smoothedPMF (ε : ℝ≥0) (hε : ε ≤ 1) (F : Finset Y) (hF : F.Nonempty)
    (p : PMF Y) : PMF Y :=
  (smoothingCoin ε hε).bind fun b => cond b (PMF.uniformOfFinset F hF) p

end GeneralSocialAgents


