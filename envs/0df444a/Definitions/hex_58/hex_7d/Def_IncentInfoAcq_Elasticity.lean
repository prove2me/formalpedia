-- Prove2me | Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
-- name    : IncentInfoAcq_Elasticity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:41.389476+00:00
-- url     : https://prove2.me/theorems/587d95fa-afe7-5125-a1c3-6d371764669f
-- title:
--   Elasticity $\eta$ (Definition 1), $\eta^{-1}(n)$ and the elasticity conditions (Definitions 2–3, footnote 21)
-- statement:
--   **Definition 1.** The elasticity of $\varphi$ is $\eta(x) = -x\varphi'(x)/\varphi(x)$, with $\eta(x) = +\infty$ where $\varphi(x) = 0$. Then $\eta^{-1}(n) = \inf\{x \ge 0 \mid \eta(x) > n\}$.
--
--   **Definition 2.** $\varphi$ satisfies **increasing elasticity above $n$** if $x \mapsto \max\{\eta(x), n\}$ is weakly increasing ($n = 1$ in Definition 2, general $n$ in §5.1).
--
--   **Definition 3.** $\varphi$ satisfies **increasing elasticity below 1** if $x \mapsto \min\{\eta(x), 1\}$ is weakly increasing.
--
--   **Footnote 21.** $\varphi$ satisfies **strictly increasing elasticity above 1** if $\eta$ single-crosses $1$ from below at a unique point $x_0$ and is strictly increasing after the cross.
--
--   **Formalization Note** $\eta$ takes values in $\overline{\mathbb R}$ (`EReal`); $\eta(0) = 0$ (Appendix D convention, also the formula's value). The monotonicity conditions are on $x > 0$. Strict increase is in $\overline{\mathbb R}$ on $[x_0,\infty)$, where $\eta = +\infty$ off the support.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Definition 1, p. 12; Definition 2 and §3, p. 13; footnote 21, p. 14; Definition 3, p. 26

import Mathlib

namespace IncentInfoAcq

/-- The finite expression `−x ϕ′(x) / ϕ(x)` of the elasticity (arXiv:2410.13978v5, Definition 1,
p. 12), used where `ϕ(x) > 0`. -/
noncomputable def etaReal (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -x * deriv ϕ x / ϕ x

/-- **Definition 1** (arXiv:2410.13978v5, p. 12): the elasticity
`η(x) = −(dϕ(x)/ϕ(x)) / (dx/x)` of the signal distribution, with `η(x) = +∞` where `ϕ(x) = 0`.

**Formalization Note** `η` takes values in `EReal`. It is defined at every real `x` by the same
formula; for a signal density `ϕ(0) > 0`, so `η(0) = 0`, which is the convention of Appendix D
(p. 58, "Extend η to zero by η(0) = 0"). Only `x ≥ 0` is used. -/
noncomputable def eta (ϕ : ℝ → ℝ) (x : ℝ) : EReal :=
  if ϕ x = 0 then ⊤ else ((etaReal ϕ x : ℝ) : EReal)

/-- `η⁻¹(n) = inf{x ∈ ℝ₊ | η(x) > n}` (arXiv:2410.13978v5, §3, p. 13 for `n = 1`; §5.1, p. 23
for general `n`).

**Formalization Note** The set is bounded below by `0`; that it is nonempty (so that the real
`sInf` is the true infimum) is the milestone "Finiteness of η⁻¹(1)" for `n = 1` and part of
Proposition 1 for general `n`. -/
noncomputable def etaInv (ϕ : ℝ → ℝ) (n : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ (n : EReal) < eta ϕ x}

/-- **Definition 2** (arXiv:2410.13978v5, p. 13; §5.1, p. 23 for general `n`): `ϕ` satisfies
**increasing elasticity above `n`** if `x ↦ max{η(x), n}` is weakly increasing on `x > 0`. -/
def IncreasingElasticityAbove (ϕ : ℝ → ℝ) (n : ℝ) : Prop :=
  MonotoneOn (fun x => max (eta ϕ x) (n : EReal)) (Set.Ioi 0)

/-- **Definition 3** (arXiv:2410.13978v5, p. 26): `ϕ` satisfies **increasing elasticity below 1**
if `x ↦ min{η(x), 1}` is weakly increasing on `x > 0`. -/
def IncreasingElasticityBelow (ϕ : ℝ → ℝ) : Prop :=
  MonotoneOn (fun x => min (eta ϕ x) 1) (Set.Ioi 0)

/-- **Strictly increasing elasticity above 1** (arXiv:2410.13978v5, footnote 21, p. 14, and
footnote 27, p. 49): `η` single-crosses `1` from below, `{x | η(x) = 1}` is a singleton `{x₀}`, and
`η` is strictly increasing after the cross.

**Formalization Note** Strict increase is in `EReal` on `[x₀, ∞)`, with `η = +∞` off the support
of `ϕ` (Definition 1). -/
def StrictlyIncreasingElasticityAbove (ϕ : ℝ → ℝ) : Prop :=
  ∃ x0 : ℝ, 0 < x0 ∧ eta ϕ x0 = 1 ∧ (∀ x, 0 < x → eta ϕ x = 1 → x = x0) ∧
    (∀ x, 0 < x → x < x0 → eta ϕ x < 1) ∧ StrictMonoOn (eta ϕ) (Set.Ici x0)

end IncentInfoAcq


