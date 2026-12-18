-- Prove2me | Definitions.hex_42.hex_49.Def_RiskBasedADL_WaterFilling
-- name    : RiskBasedADL_WaterFilling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:16.581221+00:00
-- url     : https://prove2.me/theorems/42496bd9-049c-5e57-a1ac-a7e891bb667f
-- title:
--   Water-filling demand $\sum_i(q_i-(E_i/p_\tau)t)_+$, threshold, allocation, and Sybil splits (eq. (8), Definition 2.7)
-- statement:
--   For an economy of short accounts indexed by a finite set, with execution price $p_\tau$, positions $q_i$ and equities $E_i$:
--
--   - the **demand** $G(t)=\sum_i (q_i - (E_i/p_\tau)\,t)_+$, the total buyback needed to cap every leverage at $t$ (eq. (8), p. 10; Sections A.2–A.3);
--   - the **water-filling threshold** $t^\star = \inf\{t\ge 0 : G(t)\le Q\}$;
--   - the **water-filling allocation** $x_i = (q_i - (E_i/p_\tau)\,t^\star)_+$ (Theorem 2.4, p. 10; Section A.3.1, p. 47);
--   - a **Sybil split** of an attacker $(q_A,E_A)$ (Definition 2.7, p. 13): accounts $(q_k,E_k)\in(\mathbb R_+\times\mathbb R_{++})^K$ with $\sum_k q_k=q_A$, $\sum_k E_k = E_A$.
--
--   **Formalization Note** For positive equities and $0<Q<\sum_i q_i$ the threshold is the unique root of $G(t)=Q$ (Lemma A.5). At $Q=0$ it equals $\max_i p_\tau q_i/E_i$, and at $Q=\sum_i q_i$ it equals $0$. These are the boundary conventions $t_s(0)=\lambda_{\max}(s)$ and $t_s(\sum q_i)=0$ of p. 47.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, eq. (8), p. 10; Definition 2.7, p. 13; Section A.3.1, p. 47

import Mathlib

namespace RiskBasedADL

/-- **Aggregate deleveraging demand** of an economy of short accounts (Campbell–Hey–Moallemi–Nutz,
*Risk-Based Auto-Deleveraging*, arXiv:2603.15963v2, eq. (8) and Section A.1.2, pp. 10, 41–42;
the same function `G_s`, `G_tot` appears in Sections A.2–A.3, pp. 45–47). For an execution price
`pτ`, positions `q i` and equities `E i`, `wfDemand pτ q E t = ∑ᵢ (qᵢ − (Eᵢ/pτ) t)₊`: the total
buyback needed to bring every account's leverage down to at most `t`. The accounts are indexed
by an arbitrary finite type, so the same function serves the economies of Theorems 2.9 and 2.13. -/
noncomputable def wfDemand {ι : Type*} [Fintype ι] (pτ : ℝ) (q E : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, max (q i - E i / pτ * t) 0

/-- **Water-filling leverage threshold** (arXiv:2603.15963v2, eq. (8), p. 10, and the boundary
conventions of Section A.3.1, p. 47): the least `t ≥ 0` at which the demand `wfDemand` is at most
`Q`.

**Formalization Note** For positive equities and `0 < Q < ∑ qᵢ` the demand is continuous,
nonincreasing, strictly decreasing until it reaches `0` (Lemma A.5), so this infimum is the unique
root `t⋆` of `wfDemand t = Q` of eq. (8). At `Q = 0` it is `max_i pτ qᵢ/Eᵢ` (the convention
`t_s(0) = λ_max(s)` of p. 47) and at `Q = ∑ qᵢ` it is `0` (the convention `t_s(∑ qᵢ) = 0`). For
`Q > ∑ qᵢ` it is `0` (every account is closed out); the paper never uses that range. -/
noncomputable def wfThreshold {ι : Type*} [Fintype ι] (pτ : ℝ) (q E : ι → ℝ) (Q : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ wfDemand pτ q E t ≤ Q}

/-- **The water-filling (minimax leverage) allocation** (arXiv:2603.15963v2, Theorem 2.4, p. 10,
and Section A.3.1, p. 47): account `i` buys back `(qᵢ − (Eᵢ/pτ) t⋆)₊`, where `t⋆` is the
water-filling threshold `wfThreshold`. -/
noncomputable def wfAlloc {ι : Type*} [Fintype ι] (pτ : ℝ) (q E : ι → ℝ) (Q : ℝ) (i : ι) : ℝ :=
  max (q i - E i / pτ * wfThreshold pτ q E Q) 0

/-- **Sybil split** (arXiv:2603.15963v2, Definition 2.7, p. 13): a collection
`{(q_k, E_k)}_{k=1}^K ∈ (ℝ₊ × ℝ₊₊)^K` of attacker-controlled accounts with `∑ q_k = q_A` and
`∑ E_k = E_A`. -/
def IsSybilSplit {K : ℕ} (qA EA : ℝ) (qk Ek : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ qk k) ∧ (∀ k, 0 < Ek k) ∧ ∑ k, qk k = qA ∧ ∑ k, Ek k = EA

end RiskBasedADL


