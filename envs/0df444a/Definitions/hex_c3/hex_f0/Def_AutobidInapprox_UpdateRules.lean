-- Prove2me | Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules
-- name    : AutobidInapprox_UpdateRules
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:48:23.127195+00:00
-- url     : https://prove2.me/theorems/c3f08166-dc29-5c5c-ba98-65714d3dd34d
-- title:
--   Preconditions of Lemma 4.8 and the update rules (11)-(13)
-- statement:
--   $\psi:[0,\infty]\to\mathbb R$ is a **safe update** for bound $M$, safe multiplier $m_s$ and constant $c$ if it is nondecreasing, takes values in $[1,M]$, $\psi(s')=m_s$ for all $s'<1$, and $\psi(1+s)\ge\min\{M,(1+cs)m_s\}$ for all $s>0$. The rules: (11) $\psi(r)=m_s$ for $r<1$, $M$ otherwise; (12) $m_s$ for $r<1$, $\min(M,m_sr^d)$ for $1\le r<\infty$; (13) $m_s$ for $r<1$, $\min(M,m_se^{\eta(r-1)})$ for $1\le r<\infty$; (12) and (13) take their limit $M$ at $r=\infty$.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 4.8 and (11)-(13), pp. 21-22 (PDF 23-24)

import Mathlib

noncomputable section
open Classical ENNReal

namespace AutobidInapprox

/-- The preconditions of Lemma 4.8 (arXiv:2602.09110v1, p. 21) on one autobidder's update function
`ψ`, whose argument is the cumulative value-to-payment ratio `r ∈ [0, ∞]`
(`Instance.ratio`), with multiplier bound `M`, safe multiplier `ms = m_{safe,i}` and constant
`c > 0`: `ψ` is nondecreasing with values in `[1, M]`, `ψ(s') = m_{safe,i}` for every `s' < 1`, and
`ψ(1 + s) ≥ min{M, (1 + cs) m_{safe,i}}` for every `s > 0`. -/
def IsSafeUpdate (M ms c : ℝ) (ψ : ℝ≥0∞ → ℝ) : Prop :=
  Monotone ψ ∧ (∀ r, 1 ≤ ψ r ∧ ψ r ≤ M) ∧ (∀ r, r < 1 → ψ r = ms) ∧
    ∀ s : ℝ, 0 < s → min M ((1 + c * s) * ms) ≤ ψ (ENNReal.ofReal (1 + s))

/-- The step update rule (11) (p. 22): `ψ(r) = m_{safe,i}` if `r < 1` and `M` otherwise. -/
def psiStep (ms M : ℝ) (r : ℝ≥0∞) : ℝ := if r < 1 then ms else M

/-- The polynomial update rule (12) (p. 22): `ψ(r) = m_{safe,i}` if `r < 1` and
`min(M, m_{safe,i} r^d)` if `r ≥ 1`; at `r = ∞` its limit `M`. -/
def psiPoly (ms M : ℝ) (d : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r < 1 then ms else if r = ⊤ then M else min M (ms * r.toReal ^ d)

/-- The exponential update rule (13) (p. 22): `ψ(r) = m_{safe,i}` if `r < 1` and
`min(M, m_{safe,i} e^{η(r − 1)})` if `r ≥ 1`; at `r = ∞` its limit `M`. -/
def psiExp (ms M η : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r < 1 then ms else if r = ⊤ then M else min M (ms * Real.exp (η * (r.toReal - 1)))

end AutobidInapprox


