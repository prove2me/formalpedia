-- Prove2me | Definitions.hex_8c.hex_c3.Def_AsymTradingProphets_IID
-- name    : AsymTradingProphets_IID
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:46.97211+00:00
-- url     : https://prove2.me/theorems/8cc379a3-a687-5bd6-994d-1ddd0a16bb21
-- title:
--   Section 3 — finite-support i.i.d. requests, LPIID, α_B, α_S, Γ, condition (8), solutions (10)-(11) and Algorithm 4
-- statement:
--   A distribution $D$ of support size $K$ gives tuple $(b(k),s(k))$ with probability $p(k)>0$. LPIID maximizes $T\sum_k(s(k)y_k-b(k)z_k)$ subject to $y_k+z_k\le p(k)$, $B_0+T\sum_k(z_k-y_k)\in[0,B]$, $y,z\ge0$; $\alpha_B=\sum_k z_k$, $\alpha_S=\sum_k y_k$, $\Gamma=T\alpha_S$, and (8) is $B_0+T(\alpha_B-\alpha_S)=0$. Solutions (10)-(11): $y'_k=y^*_k/(T\alpha_S)$, $z'_k=0$, $y''_k=y^*_k-y'_k$, $z''_k=z^*_k$. Algorithm 4 draws $\rho_t\sim U[0,1]$ and, on a request of type $k$, buys if $\rho_t\le z_k/p(k)$ and the inventory is 0, sells if $\rho_t\ge1-y_k/p(k)$ and the inventory is 1; line 2 (drop the initial copy w.p. 1/2) is the half start.
--
--   **Formalization Note.** Types are distinct tuples of positive probability, so the type is read off the tuple. A buy at $b(k)=+\infty$ is excluded by the constraint $z_k=0$ (the objective coefficient is $-\infty$). The printed "for all $t\in[T]$" on (6) is vacuous and dropped.
-- source:
--   arXiv:2607.01516v1, Section 3.1, p. 15 (LPIID, (5)-(9)); Section 3.4, p. 18 ((10), (11)); Algorithm 4, p. 19

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model

set_option autoImplicit false

open MeasureTheory
open Classical

namespace AsymTradingProphets

/-! Section 3 of arXiv:2607.01516v1 (pp. 14-19): i.i.d. requests from a finitely supported
distribution, the linear program `LPIID`, `α_B`, `α_S`, `Γ`, condition (8), the solutions (10)
and (11), and Algorithm 4. -/

/-- A distribution `D` with support size `K` (p. 15): type `k` is the tuple `(b(k), s(k))` and has
probability `p(k) = w k > 0`; distinct types are distinct tuples (so the type of a request can be
read off its tuple, as Algorithms 3 and 4 do). `b(k) = +∞` (`⊤`) is allowed. -/
structure FiniteTypeDist (K : ℕ) where
  /-- the type probabilities `p(k)` -/
  w : PMF (Fin K)
  /-- buying prices `b(k)` -/
  b : Fin K → WithTop ℝ
  /-- selling prices `s(k)` -/
  s : Fin K → ℝ
  w_pos : ∀ k, w k ≠ 0
  tuple_injective : Function.Injective fun k => (b k, s k)

namespace FiniteTypeDist

variable {K : ℕ}

/-- `p(k)` as a real number. -/
noncomputable def p (d : FiniteTypeDist K) (k : Fin K) : ℝ := (d.w k).toReal

/-- The distribution `D` of a price tuple: `(b(k), s(k))` with probability `p(k)`. -/
noncomputable def law (d : FiniteTypeDist K) : ProbabilityMeasure PriceTuple :=
  ⟨(d.w.map fun k => (d.b k, d.s k)).toMeasure, inferInstance⟩

/-- The ATP instance with `T` i.i.d. requests drawn from `D`, capacity `B`, initial inventory `B0`. -/
noncomputable def iidInstance (d : FiniteTypeDist K) (T B B0 : ℕ) (hB : 1 ≤ B) (hB0 : B0 ≤ B) :
    Instance :=
  ⟨T, B, B0, fun _ => d.law, hB, hB0⟩

/-- The type of a tuple (`none` outside the support). -/
noncomputable def typeOf (d : FiniteTypeDist K) (x : PriceTuple) : Option (Fin K) :=
  if h : ∃ k, (d.b k, d.s k) = x then some h.choose else none

/-- Feasibility for `LPIID` (p. 15): `y_k, z_k ≥ 0`; (5) `y_k + z_k ≤ p(k)`; (6)
`B0 + T Σ_k (z_k - y_k) ∈ [0, B]` (the printed "for all t ∈ [T]" is vacuous); and (encoding of the
objective coefficient `-b(k) = -∞`) `z_k = 0` when `b(k) = +∞`. `y_k` is the probability of
selling to, `z_k` of buying from, a request of type `k`. -/
def IIDFeasible (d : FiniteTypeDist K) (T B B0 : ℕ) (y z : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ y k) ∧ (∀ k, 0 ≤ z k) ∧ (∀ k, y k + z k ≤ d.p k) ∧
    0 ≤ (B0 : ℝ) + T * ∑ k, (z k - y k) ∧ (B0 : ℝ) + T * ∑ k, (z k - y k) ≤ B ∧
    (∀ k, d.b k = ⊤ → z k = 0)

/-- The objective `LP(y, z) = T Σ_k (s(k) y_k - b(k) z_k)` of `LPIID` (p. 15). -/
noncomputable def IIDLP (d : FiniteTypeDist K) (T : ℕ) (y z : Fin K → ℝ) : ℝ :=
  T * ∑ k, (d.s k * y k - (d.b k).untopD 0 * z k)

/-- `(y, z)` is an optimal solution of `LPIID`. -/
def IIDOptimal (d : FiniteTypeDist K) (T B B0 : ℕ) (y z : Fin K → ℝ) : Prop :=
  IIDFeasible d T B B0 y z ∧ ∀ y' z', IIDFeasible d T B B0 y' z' → IIDLP d T y' z' ≤ IIDLP d T y z

end FiniteTypeDist

/-- `α_B = Σ_k z_k` (7). -/
def alphaB {K : ℕ} (z : Fin K → ℝ) : ℝ := ∑ k, z k

/-- `α_S = Σ_k y_k` (7). -/
def alphaS {K : ℕ} (y : Fin K → ℝ) : ℝ := ∑ k, y k

/-- `Γ = T α_S` (9). -/
def Gamma {K : ℕ} (T : ℕ) (y : Fin K → ℝ) : ℝ := T * alphaS y

/-- Condition (8) (p. 15): constraint (6) holds at its lower bound,
`B0 + T (α_B - α_S) = 0`. -/
def Cond8 {K : ℕ} (T B0 : ℕ) (y z : Fin K → ℝ) : Prop :=
  (B0 : ℝ) + T * (alphaB z - alphaS y) = 0

/-- Solution (10) (p. 18): `y'_k = y*_k / (T α_S)`. -/
noncomputable def ySplit1 {K : ℕ} (T : ℕ) (y : Fin K → ℝ) : Fin K → ℝ :=
  fun k => y k / (T * alphaS y)

/-- Solution (10) (p. 18): `z'_k = 0`. -/
def zSplit1 {K : ℕ} : Fin K → ℝ := fun _ => 0

/-- Solution (11) (p. 18): `y''_k = y*_k - y'_k`. -/
noncomputable def ySplit2 {K : ℕ} (T : ℕ) (y : Fin K → ℝ) : Fin K → ℝ :=
  fun k => y k - ySplit1 T y k

/-- Solution (11) (p. 18): `z''_k = z*_k`. -/
def zSplit2 {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ := z

/-- The decision rule of Algorithm 4 (p. 19) given its uniform draws `ρ_1, …, ρ_T`: at request
`t` of type `k`, buy at `b(k)` if `ρ_t ≤ z_k / p(k)` and the inventory is `0`; sell at `s(k)` if
`ρ_t ≥ 1 - y_k / p(k)` and the inventory is `1`; otherwise skip. -/
noncomputable def alg4Act {K : ℕ} (d : FiniteTypeDist K) (T : ℕ) (y z : Fin K → ℝ)
    (ρ : Fin T → unitInterval) (h : List PriceTuple) (inv : ℕ) : Action :=
  match h.getLast? with
  | none => .skip
  | some x =>
    match d.typeOf x with
    | none => .skip
    | some k =>
      if hlt : h.length - 1 < T then
        if ((ρ ⟨h.length - 1, hlt⟩ : unitInterval) : ℝ) ≤ z k / d.p k ∧ inv = 0 then .buy
        else if 1 - y k / d.p k ≤ ((ρ ⟨h.length - 1, hlt⟩ : unitInterval) : ℝ) ∧ inv = 1 then .sell
        else .skip
      else .skip

/-- Algorithm 4 (p. 19) as an online algorithm: its randomness is `ρ_1, …, ρ_T` i.i.d. uniform on
`[0, 1]`. Line 2 (drop the initial copy with probability `1/2`) is the half start of
`OnlineAlgorithm.halfStartProfit`: the run starts with inventory `1` or `0` with probability
`1/2` each. -/
noncomputable def alg4 {K : ℕ} (d : FiniteTypeDist K) (T : ℕ) (y z : Fin K → ℝ) :
    OnlineAlgorithm where
  Ω := Fin T → unitInterval
  ν := volume
  act := alg4Act d T y z

end AsymTradingProphets


