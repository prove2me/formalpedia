-- Prove2me | Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism
-- name    : RiskBasedADL_Mechanism
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:10.263081+00:00
-- url     : https://prove2.me/theorems/557ce660-c3aa-5e0b-9000-74020c21db44
-- title:
--   ADL mechanisms on $S=(\mathbb R_+\times\mathbb R_{++})^n$, Assumptions A.9–A.11, the water-filling mechanism $F^{WF}$
-- statement:
--   **State space (Section A.3, pp. 45–46).** $S=(\mathbb R_+\times\mathbb R_{++})^n$, with states $s=(q_i,E_i)_i$. The leverage is $\lambda_i(s)=p_\tau q_i/E_i$, and $M(s)$ is the set of accounts attaining $\max_j\lambda_j(s)$.
--
--   An **ADL mechanism** is a family $\{F_Q:S\to S\}_{Q\ge0}$, with buybacks $x_i(s,Q)=q_i-q_i(F_Q(s))$.
--
--   - **A.9:** for $Q\in[0,\sum_i q_i]$, $F_Q(s)=(q_i-x_i(s,Q),E_i)_i$ with $x_i\in[0,q_i]$ and $\sum_i x_i=Q$.
--   - **A.10 (path-independence):** $F_{Q_1+Q_2}(s)=F_{Q_2}(F_{Q_1}(s))$ for $Q_1,Q_2\ge0$ with $Q_1+Q_2\le\sum_i q_i$.
--   - **A.11 (leverage priority):** for every $s$ there is $\delta>0$ with $x_i(s,Q)=0$ for all $i\notin M(s)$ and all $Q\in(0,\delta)$.
--
--   **Water-filling mechanism (p. 47):** $x^{WF}_i(s,Q)=(q_i-(E_i/p_\tau)t_s(Q))_+$, where $t_s$ is the water-filling threshold of the state. The boundary conventions are $t_s(0)=\lambda_{\max}(s)$ and $t_s(\sum q_i)=0$.
--
--   **Formalization Note** Mechanisms are indexed by $Q\in\mathbb R$, but every axiom uses only $Q\ge0$. That $F^{WF}_Q(s)$ lies in $S$ is proved inside the definition.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Section A.3, pp. 45–47

import Mathlib
import Definitions.hex_42.hex_49.Def_RiskBasedADL_WaterFilling

namespace RiskBasedADL

/-- **The state space** `S = (ℝ₊ × ℝ₊₊)ⁿ` of Section A.3 (arXiv:2603.15963v2, p. 45; also p. 14):
a state `s = (qᵢ, Eᵢ)ᵢ` records a short position size `qᵢ ≥ 0` and an equity `Eᵢ > 0` for each
of the `n` accounts (indexed by `Fin n`). -/
def State (n : ℕ) : Type :=
  {s : (Fin n → ℝ) × (Fin n → ℝ) // (∀ i, 0 ≤ s.1 i) ∧ ∀ i, 0 < s.2 i}

namespace State

variable {n : ℕ}

/-- position sizes `qᵢ` of a state -/
def q (s : State n) : Fin n → ℝ := s.val.1

/-- equities `Eᵢ` of a state -/
def E (s : State n) : Fin n → ℝ := s.val.2

/-- total position `∑ᵢ qᵢ` -/
def totalQ (s : State n) : ℝ := ∑ i, s.q i

/-- Leverage as a function of the state, `λᵢ(s) = pτ qᵢ / Eᵢ` (p. 46). -/
noncomputable def lam (pτ : ℝ) (s : State n) (i : Fin n) : ℝ := pτ * s.q i / s.E i

/-- `M(s) = {i : λᵢ(s) = max_j λ_j(s)}`, the accounts attaining the maximal leverage (p. 46),
written as `{i : λ_j(s) ≤ λᵢ(s) for all j}`. -/
def maxSet (pτ : ℝ) (s : State n) : Set (Fin n) := {i | ∀ j, s.lam pτ j ≤ s.lam pτ i}

/-- `max_i λᵢ(s)` (written `⨆` over the finite index; it is the maximum when `n ≥ 1`). -/
noncomputable def maxLam (pτ : ℝ) (s : State n) : ℝ := ⨆ i, s.lam pτ i

end State

/-- **An ADL mechanism** `{F_Q : S → S}_{Q ≥ 0}` (p. 46): `F Q s` is the post-ADL state after a
total buyback `Q` has been allocated in state `s`.

**Formalization Note** Indexed by `Q : ℝ`; only `Q ≥ 0` is ever used (every axiom below
quantifies over `Q ≥ 0`). -/
abbrev Mechanism (n : ℕ) : Type := ℝ → State n → State n

namespace Mechanism

variable {n : ℕ}

/-- The buyback `xᵢ(s, Q) = qᵢ − q_i(F_Q(s))` implied by a mechanism (eq. (46), p. 46). -/
def x (F : Mechanism n) (s : State n) (Q : ℝ) (i : Fin n) : ℝ := s.q i - (F Q s).q i

end Mechanism

/-- **Assumption A.9** (p. 46): for every `s ∈ S` and `Q ∈ [0, ∑ qᵢ]`,
`F_Q(s) = (qᵢ − xᵢ(s, Q), Eᵢ)ᵢ` with `xᵢ(s, Q) ∈ [0, qᵢ]` and `∑ᵢ xᵢ(s, Q) = Q`. -/
def AssumptionA9 {n : ℕ} (F : Mechanism n) : Prop :=
  ∀ (s : State n) (Q : ℝ), 0 ≤ Q → Q ≤ s.totalQ →
    (F Q s).E = s.E ∧ (∀ i, 0 ≤ F.x s Q i ∧ F.x s Q i ≤ s.q i) ∧ ∑ i, F.x s Q i = Q

/-- **Assumption A.10** (Path-independence, p. 46): for every `s ∈ S` and `Q₁, Q₂ ≥ 0` with
`Q₁ + Q₂ ≤ ∑ qᵢ`, `F_{Q₁+Q₂}(s) = F_{Q₂}(F_{Q₁}(s))`. -/
def AssumptionA10 {n : ℕ} (F : Mechanism n) : Prop :=
  ∀ (s : State n) (Q₁ Q₂ : ℝ), 0 ≤ Q₁ → 0 ≤ Q₂ → Q₁ + Q₂ ≤ s.totalQ →
    F (Q₁ + Q₂) s = F Q₂ (F Q₁ s)

/-- **Assumption A.11** (Leverage priority, p. 46): for every state `s`, for sufficiently small
`Q > 0` one has `xᵢ(s, Q) = 0` for all `i ∉ M(s)`; "sufficiently small" is "there is `δ > 0` such
that this holds for every `Q ∈ (0, δ)`". -/
def AssumptionA11 {n : ℕ} (pτ : ℝ) (F : Mechanism n) : Prop :=
  ∀ s : State n, ∃ δ > 0, ∀ Q : ℝ, 0 < Q → Q < δ → ∀ i ∉ s.maxSet pτ, F.x s Q i = 0

/-- **The water-filling (minimax leverage) mechanism** `F^WF` (Section A.3.1, p. 47):
`x^WF_i(s, Q) = (qᵢ − (Eᵢ/pτ) t_s(Q))₊` and `F^WF_Q(s) = (qᵢ − x^WF_i(s, Q), Eᵢ)ᵢ`, where `t_s(Q)`
is the unique root of `G_s(t) = Q` for `Q ∈ (0, ∑ qᵢ)`, `t_s(0) = λ_max(s)` and
`t_s(∑ qᵢ) = 0` (`wfThreshold`, whose Formalization Note records these three cases).

**Formalization Note** The residual position `qᵢ − x^WF_i = min(qᵢ, (Eᵢ/pτ) t_s(Q))` is
nonnegative because `t_s(Q) ≥ 0` and `pτ > 0`, so `F^WF_Q(s) ∈ S`; the proof of this is part of
the definition. For `Q > ∑ qᵢ` (never used) every position is closed. -/
noncomputable def wfMech {n : ℕ} (pτ : ℝ) (hpτ : 0 < pτ) : Mechanism n := fun Q s =>
  ⟨(fun i => s.q i - wfAlloc pτ s.q s.E Q i, s.E), by
    refine ⟨fun i => ?_, s.property.2⟩
    have ht : 0 ≤ wfThreshold pτ s.q s.E Q := Real.sInf_nonneg (fun t ht => ht.1)
    have hE : 0 < s.E i := s.property.2 i
    have hq : 0 ≤ s.q i := s.property.1 i
    have h2 : 0 ≤ s.E i / pτ * wfThreshold pτ s.q s.E Q := by positivity
    show 0 ≤ s.q i - max (s.q i - s.E i / pτ * wfThreshold pτ s.q s.E Q) 0
    rcases le_total (s.q i - s.E i / pτ * wfThreshold pτ s.q s.E Q) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith⟩

end RiskBasedADL


