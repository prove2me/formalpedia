-- Prove2me | Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks
-- name    : ContractMechDesigner_Benchmarks
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:41.857558+00:00
-- url     : https://prove2.me/theorems/36a1add2-0fbb-5e97-8562-fe4c60c78277
-- title:
--   Definitions 4.1, 4.2, 5.2 — $U_{\mathrm{sb}}$, $U_{\mathrm{fb}}$, anonymous pricing and $U_{\mathrm{posted}}$
-- statement:
--   For $n$ i.i.d. contributions with law $F$: $U_{\mathrm{sb}}(n)=\mathbb E[\max_i(\phi(w_i))^+]$ (Definition 4.1) and $U_{\mathrm{fb}}(n)=\mathbb E[(w_{\max})^+]$ (Definition 4.2 as used on p. 18 and in the proofs).
--
--   **Anonymous pricing** (Definition 5.2) with price $p\ge0$: $W(c)=\{i:c_i\le p\}$, the task goes uniformly at random to a member of $W(c)$, who is paid $p$. Under contract $t$ the intermediary posts a price maximizing her expected utility; `postedUtility` is the principal's payoff when the optimal price best for the principal is posted, and $U_{\mathrm{posted}}$ (`postedPayoff`) its supremum over $t\in\mathbb R^m_+$.
--
--   **Formalization Note.** Definition 4.2 prints $\mathbb E[\max_iw_i]$; the text after it and every proof use $\mathbb E[(w_{\max})^+]$. Definition 5.2 prints $p\in\mathbb R^m_+$; the price is a scalar.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Definitions 4.1–4.2, pp. 17–18 (PDF 18–19); Definition 5.2, pp. 20–21 (PDF 21–22)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-!
# Benchmarks and the anonymous-pricing intermediary

Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Definitions 4.1–4.2, pp. 17–18 (PDF 18–19); Definition 5.2 and the discussion after it,
pp. 20–21 (PDF 21–22).

**Formalization Note.**
* `secondBest μ n = E_{w∼F^{⊗n}}[max_i (ϕ(w_i))^+]` (Definition 4.1) and
  `firstBest μ n = E_{w∼F^{⊗n}}[(w_max)^+]` for `n` i.i.d. contributions with law `μ`. Definition 4.2
  prints `U_fb = E[max_i w_i]`; the sentence that follows it (p. 18, "the expectation of the maximum
  value between 0 and the first order statistic") and every proof (pp. 38, 40, 44, 47) use
  `E[(w_max)^+]`, which is used here. The integrands are bounded measurable functions whenever `μ`
  is carried by `(−∞, r]` (contributions are `r − c` with `c ≥ 0`), so these are genuine
  expectations; `ϕ` is evaluated only on a null set outside `vvDomain μ`.
* `anonMech n p` is the anonymous pricing mechanism of Definition 5.2 with the scalar price `p`
  (the paper prints `p ∈ ℝ^m_+`; the price is compared with the scalar costs `c_i ≤ p` and paid as
  `p·x_i`, so it is a scalar `p ≥ 0`): the task goes uniformly at random to an agent of
  `W(c) = {i : c_i ≤ p}`, who is paid `p`.
* `IsOptimalAnonPrice I t p`: `p ≥ 0` maximizes the intermediary's expected utility among anonymous
  prices. `postedUtility I t` is the principal's payoff when the intermediary posts an optimal price,
  ties among optimal prices being resolved in the principal's favour (the same convention as the
  allocation at zero virtual value in `optMech`); `postedPayoff I` (`U_posted`) is its supremum over
  contracts `t ∈ ℝ^m_+`.
-/

noncomputable section

variable {n m : ℕ}

/-- The second-best benchmark `U_sb = E_{w∼F^{⊗n}}[max_i (ϕ(w_i))^+]` (Definition 4.1, p. 17). -/
def secondBest (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) : ℝ :=
  ∫ w, max (⨆ i, virtualValue μ (w i)) 0 ∂(Measure.pi fun _ : Fin n => μ)

/-- The first-best benchmark `U_fb = E_{w∼F^{⊗n}}[(w_max)^+]` (Definition 4.2, pp. 17–18). -/
def firstBest (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) : ℝ :=
  ∫ w, max (⨆ i, w i) 0 ∂(Measure.pi fun _ : Fin n => μ)

/-- The allocation of Definition 5.2: `x†_i(c) = 1{i ∈ W(c)}/|W(c)|`, `W(c) = {j : c_j ≤ p}`. -/
def anonAlloc (p : ℝ) (c : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact if c i ≤ p then 1 / ((Finset.univ.filter fun j => c j ≤ p).card : ℝ) else 0

/-- The anonymous pricing mechanism with price `p` (Definition 5.2, pp. 20–21):
`p†_i(c) = p · x†_i(c)`. -/
def anonMech (n : ℕ) (p : ℝ) : Mechanism n where
  x := anonAlloc p
  p := fun c i => p * anonAlloc p c i

/-- The intermediary's expected utility from the anonymous price `p` under contract `t`. -/
def anonUtility (I : Instance n m) (t : Fin m → ℝ) (p : ℝ) : ℝ :=
  intermediaryUtility I t (anonMech n p)

/-- `p ≥ 0` is an optimal anonymous price for the intermediary under contract `t`. -/
def IsOptimalAnonPrice (I : Instance n m) (t : Fin m → ℝ) (p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ p', 0 ≤ p' → anonUtility I t p' ≤ anonUtility I t p

/-- The principal's equilibrium payoff under contract `t` when the intermediary is restricted to
anonymous pricing (§5, p. 21). -/
def postedUtility (I : Instance n m) (t : Fin m → ℝ) : ℝ :=
  sSup {u | ∃ p, IsOptimalAnonPrice I t p ∧ u = principalUtilityOf I t (anonMech n p)}

/-- `U_posted`: the principal's optimal payoff under anonymous pricing (Theorem 5.1, p. 21). -/
def postedPayoff (I : Instance n m) : ℝ :=
  sSup (postedUtility I '' {t | IsContract t})

end

end ContractMechDesigner


