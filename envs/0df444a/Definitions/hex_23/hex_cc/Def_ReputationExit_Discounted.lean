-- Prove2me | Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
-- name    : ReputationExit_Discounted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:30.158775+00:00
-- url     : https://prove2.me/theorems/23cce5c7-5b3b-5187-b917-ba579896ec05
-- title:
--   Discounted game: Stackelberg-action correspondence, Assumption 4 and asymptotic incentive compatibility
-- statement:
--   Appendix B objects on the environment with discount $\delta\in(0,1)$: the correspondence $c^*(\delta)=\arg\max_c\min_{a\in N(c)}\sum_t\delta^t f^{t+1}v$ as a subset of $\mathbb R$; Assumption 4 (for every $\delta$ the minimizing Nash reply $a(c)$ is unique and $f^*(c)=f(a(c),c)$ is strictly increasing); and Definition B.1, asymptotic strict and weak $c^*$ incentive compatibility of a selection $c^*(\delta)$ (there is $\underline\delta<1$ such that the inequality with $\delta V_*(\delta)$ and $\delta\bar V_0(\delta)$ holds for all $\delta\in(\underline\delta,1)$, all $\beta\in[0,1]$ and all $\alpha\in N(\beta c^*(\delta))$).
-- source:
--   arXiv:2404.18884v8, Appendix B, Assumption 4, Definition B.1, pp. 38-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

/-!
# The discounted game (Appendix B, pp. 38--42)

The discounted game is the game of `Def_ReputationExit_Model` with discount `δ ∈ (0,1)`: payoffs
`∑_t δ^t v_t ∏_{s≤t} f_s`, repeated values `f v/(1-δf)`, and the incentive inequalities of
Definition B.1 carry `δ V_*(δ)` and `δ \bar V_0(δ)` (`Env.StrictICAt δ`).
-/

namespace ReputationExit

open Filter Set

noncomputable section

namespace Env

variable {R Y : Type*} (E : Env R Y)

/-- `c*(δ) = argmax_c min_{a∈N(c)} ∑ δ^t f^{t+1} v` as a subset of `ℝ` (p. 39). -/
def stackelbergSet (δ : ℝ) : Set ℝ := Subtype.val '' E.stackelbergActions δ

/-- Assumption 4: for every `δ ∈ (0,1)` the minimizing Nash reply
`a(c) = argmin_{a∈N(c)} ∑ δ^t f(a,c)^{t+1} v(a,c)` is single-valued and
`f*(c) = f(a(c),c)` is strictly increasing in `c`. -/
def Assumption4 : Prop :=
  ∃ a : ℝ → E.C → R, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    (∀ c : E.C, {r ∈ E.resp (PMF.pure c) | ∀ r' ∈ E.resp (PMF.pure c),
        E.repeatedValue δ r c ≤ E.repeatedValue δ r' c} = {a δ c}) ∧
    StrictMono (fun c : E.C => E.surv (a δ c) c)

/-- Definition B.1: asymptotic `c*` incentive compatibility for a selection `cs δ ∈ c*(δ)`:
there is `\underline δ < 1` such that for all `δ ∈ (\underline δ, 1)`, all `β ∈ [0,1]` and
`α ∈ N(β c*(δ))`, `f(α,c*(δ))[v(α,c*(δ)) + δ V_*(δ)] > f(α,0)[v(α,0) + δ \bar V_0(δ)]`. -/
def AsymptoticStrictIC (cs : ℝ → E.C) : Prop :=
  ∃ δlow < 1, ∀ δ ∈ Set.Ioo δlow 1, 0 < δ → E.StrictIC δ (cs δ)

/-- Definition B.1, weak version. -/
def AsymptoticWeakIC (cs : ℝ → E.C) : Prop :=
  ∃ δlow < 1, ∀ δ ∈ Set.Ioo δlow 1, 0 < δ → E.WeakIC δ (cs δ)

end Env

end

end ReputationExit


