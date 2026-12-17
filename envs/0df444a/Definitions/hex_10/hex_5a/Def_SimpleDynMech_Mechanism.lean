-- Prove2me | Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
-- name    : SimpleDynMech_Mechanism
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:46.78473+00:00
-- url     : https://prove2.me/theorems/105ae474-f418-53c1-b269-7de016d2e47c
-- title:
--   Anonymous direct mechanism, utility recursion (U), (IC) and (VP)
-- statement:
--   An **anonymous mechanism** in direct form gives, for every period $t$, an allocation $r_t:[0,1]\to[0,1]$ (probability that a buyer bidding $v$ is served in period $t$) and a payment $p_t:[0,1]\to[0,1]$ (his expected payment in period $t$), depending only on the current bid. The **utility** of a type-$v$ buyer present in period $t$ is given by the recursion (U): $U_{T+1}\equiv0$ and
--   $$U_t(v)=\sup_{\bar v\in[0,1]}\big\{\delta_t v\,r_t(\bar v)-p_t(\bar v)+(1-r_t(\bar v))\,U_{t+1}(v)\big\}.$$
--   The mechanism is **incentive compatible** if the truthful bid $\bar v=v$ attains this supremum for every $v\in[0,1]$ and every $t$, and satisfies **voluntary participation** if $p_t(0)=0$ for every $t$.
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Section 2, p. 10

import Mathlib
import Definitions.hex_55.hex_88.Def_SimpleDynMech_Market

namespace SimpleDynMech

/-!
# Anonymous direct mechanisms, the utility recursion (U), (IC) and (VP)

Correa, Cristi and Vargas Koch, *The Simplicity of Optimal Dynamic Mechanisms*,
arXiv:2410.11738v1, Section 2, p. 10: the direct form `(r_t, p_t)` of an anonymous mechanism, the
utility recursion (U), incentive compatibility and voluntary participation.

**Formalization Note.**
* Periods are `t = 0, …, T-1` (the paper's `1, …, T`). A mechanism is its direct form: for every
  period `t < T` an allocation `r t : [0,1] → [0,1]` (probability that a buyer bidding `v` is served
  in period `t`) and a payment `p t : [0,1] → [0,1]` (his expected payment in period `t`). They are
  Lean functions `ℝ → ℝ`; only their values on `[0,1]` (and for `t < T`) are constrained or used.
  Anonymity is built in: `r t`, `p t` depend only on the current bid.
* `utility m M t v` is the paper's `U_t(v)`, defined by the recursion (U):
  `U_T ≡ 0` (the paper's `U_{T+1}`) and
  `U_t(v) = sup_{v̄ ∈ [0,1]} {δ_t v r_t(v̄) − p_t(v̄) + (1 − r_t(v̄)) U_{t+1}(v)}`.
  The supremum is a real `sSup` of a nonempty set bounded above (because `r_t, p_t ∈ [0,1]` on
  `[0,1]`), so it is the paper's maximum whenever the maximum exists. It is computed backwards by
  `utilityAux m M k = U_{T-k}`; `utility m M t v = 0` for `t ≥ T`.
* `IsIC m M`: for every `t < T` and every `v ∈ [0,1]` the truthful bid `v̄ = v` attains the
  supremum in (U), i.e. it beats every misreport `v̄ ∈ [0,1]` (p. 10). Then
  `U_t(v) = δ_t v r_t(v) − p_t(v) + (1 − r_t(v)) U_{t+1}(v)`, the constraint (IC) of (RM).
* `IsVP m M`: `p_t(0) = 0` for every `t < T`, the paper's normalization of voluntary participation
  (p. 10). -/

open Set

/-- An anonymous mechanism in direct form for the market `m` (p. 10): allocation functions
`r t : [0,1] → [0,1]` and payment functions `p t : [0,1] → [0,1]`, `t < T`. -/
structure Mechanism (m : Market) where
  /-- Allocation: `r t v` is the probability that a buyer bidding `v` is served in period `t`. -/
  r : ℕ → ℝ → ℝ
  /-- Payment: `p t v` is the expected payment in period `t` of a buyer bidding `v`. -/
  p : ℕ → ℝ → ℝ
  r_mem : ∀ t < m.T, ∀ v ∈ Icc (0 : ℝ) 1, r t v ∈ Icc (0 : ℝ) 1
  p_mem : ∀ t < m.T, ∀ v ∈ Icc (0 : ℝ) 1, p t v ∈ Icc (0 : ℝ) 1

/-- Expected utility of a type-`v` buyer present in period `t` who bids `b` now and then obtains
the continuation utility `cont` if not served: `δ_t v r_t(b) − p_t(b) + (1 − r_t(b)) · cont`. -/
def bidPayoff {m : Market} (M : Mechanism m) (t : ℕ) (v b cont : ℝ) : ℝ :=
  m.δ t * v * M.r t b - M.p t b + (1 - M.r t b) * cont

/-- Backward computation of (U): `utilityAux m M k = U_{T-k}` (periods `0, …, T-1`), with
`utilityAux m M 0 = 0` (the paper's `U_{T+1} ≡ 0`). -/
noncomputable def utilityAux {m : Market} (M : Mechanism m) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun v =>
      sSup ((fun b => bidPayoff M (m.T - (k + 1)) v b (utilityAux M k v)) '' Icc (0 : ℝ) 1)

/-- The utility `U_t(v)` of a type-`v` buyer present in period `t` (recursion (U), p. 10); it is
`0` for `t ≥ T`. -/
noncomputable def utility {m : Market} (M : Mechanism m) (t : ℕ) (v : ℝ) : ℝ :=
  utilityAux M (m.T - t) v

/-- Incentive compatibility (p. 10): in every period `t < T` the maximum in (U) is attained at the
truthful bid, for every type `v ∈ [0,1]`. -/
def IsIC {m : Market} (M : Mechanism m) : Prop :=
  ∀ t < m.T, ∀ v ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
    bidPayoff M t v b (utility M (t + 1) v) ≤ bidPayoff M t v v (utility M (t + 1) v)

/-- Voluntary participation, normalized (p. 10): `p_t(0) = 0` for every period `t < T`. -/
def IsVP {m : Market} (M : Mechanism m) : Prop :=
  ∀ t < m.T, M.p t 0 = 0

end SimpleDynMech


