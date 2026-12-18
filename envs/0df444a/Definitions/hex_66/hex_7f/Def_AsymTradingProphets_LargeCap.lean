-- Prove2me | Definitions.hex_66.hex_7f.Def_AsymTradingProphets_LargeCap
-- name    : AsymTradingProphets_LargeCap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:05.688242+00:00
-- url     : https://prove2.me/theorems/667fd240-1027-5591-b2aa-8ab2c900af6c
-- title:
--   Appendix D — walks with blocked steps, the process of Algorithm 3 (ξ_t, X_t, M^+_t, profit) and the lazy walk of Lemma D.7
-- statement:
--   For steps $\xi_t\in\{-1,0,1\}$ the walk on $[0,B]$ is $X_t=X_{t-1}+\xi_t\,\mathbf 1[X_{t-1}+\xi_t\in[0,B]]$ and the unbounded walk is $U_t=U_{t-1}+\xi_t$. Algorithm 3 on $(y,z)$ sets $\tau=T-\lceil13\log B\sqrt{T/\alpha_S}\rceil$, draws types $k_t$ and $\rho_t\sim U[0,1]$, attempts $\xi_t=-\mathbf 1[\rho_t\ge1-y_{k_t}/p(k_t)]+\mathbf 1[\rho_t\le z_{k_t}/p(k_t)]\mathbf 1[t\le\tau]$, and its inventory is the walk $X$ from $B_0$; $M^+_t$ counts buys blocked at $B$ up to $t$; it sells at $s(k_t)$ and buys at $b(k_t)$ when the attempt is not blocked. The lazy walk $\tilde X$ of Lemma D.7 starts at 0 with steps $\pm1$ of probability $a$ each; $\tilde X^-_T$ counts the rounds blocked at 0.
--
--   **Formalization Note.** The printed indicator $\mathbf 1[t\ge\tau+1]$ in $\xi_t$ (p. 28) is a typo for $\mathbf 1[t\le\tau]$ (Algorithm 3 line 7; $\Pr[\xi_t=1]=\alpha_B$ for $t\le\tau$, p. 29). The lazy steps are realized from uniform draws ($\tilde\xi_t=1$ if $\tilde\rho_t<a$, $-1$ if $\tilde\rho_t>1-a$). $\log$ is natural.
-- source:
--   arXiv:2607.01516v1, Algorithm 3, p. 16; Appendix D.1, pp. 28-29; proof of Lemma D.4, p. 31; Lemma D.7, p. 34

import Mathlib
import Definitions.hex_8c.hex_c3.Def_AsymTradingProphets_IID

set_option autoImplicit false

open MeasureTheory
open Classical

namespace AsymTradingProphets

/-! Appendix D of arXiv:2607.01516v1 (pp. 28-37): walks with blocked steps, the process
of Algorithm 3 (Appendix D.1) and the lazy walk of Lemma D.7. Times are `t ∈ [T] = {1, …, T}`;
a step sequence `ξ : ℕ → ℤ` is read at `ξ 1, ξ 2, …`. -/

/-- The walk on `[0, B]` with blocked steps: `X_0 = x0`,
`X_t = X_{t-1} + ξ_t · 1[X_{t-1} + ξ_t ∈ [0, B]]` (pp. 29, 34). -/
def boundedWalk (B x0 : ℤ) (ξ : ℕ → ℤ) : ℕ → ℤ
  | 0 => x0
  | t + 1 =>
    if 0 ≤ boundedWalk B x0 ξ t + ξ (t + 1) ∧ boundedWalk B x0 ξ t + ξ (t + 1) ≤ B then
      boundedWalk B x0 ξ t + ξ (t + 1)
    else boundedWalk B x0 ξ t

/-- The unbounded walk `U_0 = x0`, `U_t = U_{t-1} + ξ_t` (p. 31). -/
def freeWalk (x0 : ℤ) (ξ : ℕ → ℤ) (t : ℕ) : ℤ :=
  x0 + ∑ s ∈ Finset.Icc 1 t, ξ s

/-- `min{0, min_{t ∈ [τ]} U_t}` (Claim D.6; equal to `0` when `τ = 0`). -/
def runningMinZero (U : ℕ → ℤ) (τ : ℕ) : ℤ :=
  (Finset.Icc 1 τ).fold min 0 U

/-- The probability space of Algorithm 3 on `T` i.i.d. requests: the types `k_1, …, k_T` and the
uniform draws `ρ_1, …, ρ_T` (Lean index `t - 1` for time `t`). -/
abbrev Alg3Space (K T : ℕ) := (Fin T → Fin K) × (Fin T → unitInterval)

/-- The law of `(k_t, ρ_t)_{t ∈ [T]}`: types i.i.d. with `Pr[k_t = k] = p(k)`, independent of the
`ρ_t`, which are i.i.d. uniform on `[0, 1]`. -/
noncomputable def alg3Law {K : ℕ} (d : FiniteTypeDist K) (T : ℕ) : Measure (Alg3Space K T) :=
  (Measure.pi fun _ => d.w.toMeasure).prod volume

/-- `τ = T - ⌈13 log B · √(T / α_S)⌉` (Algorithm 3 line 2, (12)); natural logarithm. -/
noncomputable def alg3Tau {K : ℕ} (T B : ℕ) (y : Fin K → ℝ) : ℤ :=
  (T : ℤ) - ⌈13 * Real.log B * Real.sqrt (T / alphaS y)⌉

/-- The attempted action `ξ_t` of Algorithm 3 run on `(y, z)` (p. 28, Algorithm 3 lines 7-10):
`ξ_t = -1[1 - y_{k_t}/p(k_t) ≤ ρ_t ≤ 1] + 1[0 ≤ ρ_t ≤ z_{k_t}/p(k_t)] · 1[t ≤ τ]` for `t ∈ [T]`
(corrected indicator: the printed `1[t ≥ τ + 1]` contradicts line 7 of Algorithm 3 and
`Pr[ξ_t = 1] = α_B` for `t ≤ τ` on p. 29), and `0` outside `[T]`. -/
noncomputable def alg3Xi {K : ℕ} (d : FiniteTypeDist K) (T B : ℕ) (y z : Fin K → ℝ)
    (ω : Alg3Space K T) (t : ℕ) : ℤ :=
  if h : 1 ≤ t ∧ t ≤ T then
    -(if 1 - y (ω.1 ⟨t - 1, by omega⟩) / d.p (ω.1 ⟨t - 1, by omega⟩) ≤
          ((ω.2 ⟨t - 1, by omega⟩ : unitInterval) : ℝ) then 1 else 0) +
      (if ((ω.2 ⟨t - 1, by omega⟩ : unitInterval) : ℝ) ≤
            z (ω.1 ⟨t - 1, by omega⟩) / d.p (ω.1 ⟨t - 1, by omega⟩) ∧
          (t : ℤ) ≤ alg3Tau T B y then 1 else 0)
  else 0

/-- The inventory `X_t` of Algorithm 3 after request `t` (p. 29): `X_0 = B0`,
`X_t = X_{t-1} + ξ_t · 1[X_{t-1} + ξ_t ∈ [0, B]]`. -/
noncomputable def alg3X {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (y z : Fin K → ℝ)
    (t : ℕ) (ω : Alg3Space K T) : ℤ :=
  boundedWalk B B0 (alg3Xi d T B y z ω) t

/-- `M^+_t = Σ_{t' ≤ t} 1[ξ_{t'} = 1 ∧ X_{t'-1} = B]`, the number of buys blocked by the
capacity up to request `t` (p. 29). -/
noncomputable def alg3Mplus {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (y z : Fin K → ℝ)
    (t : ℕ) (ω : Alg3Space K T) : ℕ :=
  ((Finset.Icc 1 t).filter fun s =>
    alg3Xi d T B y z ω s = 1 ∧ alg3X d T B B0 y z (s - 1) ω = B).card

/-- The profit of Algorithm 3 (p. 16): at each `t ∈ [T]` it sells at `s(k_t)` when `ξ_t = -1` and
`X_{t-1} ≠ 0`, and buys at `b(k_t)` when `ξ_t = 1` and `X_{t-1} ≠ B`. -/
noncomputable def alg3Profit {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (y z : Fin K → ℝ)
    (ω : Alg3Space K T) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    if h : 1 ≤ t ∧ t ≤ T then
      (if alg3Xi d T B y z ω t = -1 ∧ alg3X d T B B0 y z (t - 1) ω ≠ 0 then
          d.s (ω.1 ⟨t - 1, by omega⟩) else 0) -
        (if alg3Xi d T B y z ω t = 1 ∧ alg3X d T B B0 y z (t - 1) ω ≠ B then
          (d.b (ω.1 ⟨t - 1, by omega⟩)).untopD 0 else 0)
    else 0

/-- The steps `ξ̃_t` of the lazy walk of Lemma D.7 with parameter `a ∈ [0, 1/2]`, realized from
i.i.d. uniform `ρ̃_t`: `ξ̃_t = 1` if `ρ̃_t < a`, `-1` if `ρ̃_t > 1 - a`, `0` otherwise, so that
`Pr[ξ̃_t = 1] = Pr[ξ̃_t = -1] = a` independently over `t ∈ [T]`. -/
noncomputable def lazyStep (a : ℝ) (T : ℕ) (ω : Fin T → unitInterval) (t : ℕ) : ℤ :=
  if h : 1 ≤ t ∧ t ≤ T then
    (if ((ω ⟨t - 1, by omega⟩ : unitInterval) : ℝ) < a then 1
      else if 1 - a < ((ω ⟨t - 1, by omega⟩ : unitInterval) : ℝ) then -1 else 0)
  else 0

/-- The lazy walk `X̃_t` of Lemma D.7 on `[0, B]` from `X̃_0 = 0` with blocked steps. -/
noncomputable def lazyWalk (a : ℝ) (T B : ℕ) (t : ℕ) (ω : Fin T → unitInterval) : ℤ :=
  boundedWalk B 0 (lazyStep a T ω) t

/-- `X̃^-_T` (Lemma D.7, written `M̃^-_T` in Lemma D.8): the number of rounds `t ∈ [T]` blocked by
the left boundary, `X̃_{t-1} = 0` and `ξ̃_t = -1`. -/
noncomputable def lazyLeftBlocks (a : ℝ) (T B : ℕ) (ω : Fin T → unitInterval) : ℕ :=
  ((Finset.Icc 1 T).filter fun t => lazyWalk a T B (t - 1) ω = 0 ∧ lazyStep a T ω t = -1).card

end AsymTradingProphets


