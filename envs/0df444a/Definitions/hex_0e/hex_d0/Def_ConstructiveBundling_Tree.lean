-- Prove2me | Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree
-- name    : ConstructiveBundling_Tree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:54.341362+00:00
-- url     : https://prove2.me/theorems/0ed0fba5-8629-5c22-8e12-878cd2206136
-- title:
--   Nested and tree menus, sold-alone quantity, root conditions, least-favorite good, branching condition
-- statement:
--   **Definition 3.** A menu is **nested** if any two of its bundles are ordered by inclusion.
--
--   **Definition 4.** A menu is a **tree menu** if (1) some $b_i \ne \emptyset$ in it satisfies $b_i \subseteq b_j$ for every non-empty $b_j$ in it, and (2) it contains $b_k, b_l$ with $b_k \not\subseteq b_l$ and $b_l \not\subseteq b_k$.
--
--   **Definition 5.** The **sold-alone quantity** of $b$ is $Q(b) = 1 - F(t_b)$ where $\varphi(b, t_b) = 0$.
--
--   **Root conditions (Proposition 5).** (1) $\{b^{root}\} = \arg\max_{\tilde b} Q(\tilde b)$; (2) $v(b, \overline t) < v(b^{root}, \overline t)$ for every $b \not\supseteq b^{root}$.
--
--   **Least-favorite good.** $\{i\} = \arg\max_j v(b^* \setminus \{j\}, \overline t)$ and $\{i\} = \arg\min_{j : b^{root} \cup \{j\} \ne b^{root}} v(b^{root} \cup \{j\}, \overline t)$.
--
--   **Branching condition (Appendix D.3).** There are $\lambda_1, \lambda_2, \mu_1, \mu_2$ with (8) $\varphi(b^{root} \cup \{i\}, \cdot)$ and $\varphi(b^* \setminus \{i\}, \cdot)$ equal to $\lambda_k \varphi(b^*, \cdot) + (1-\lambda_k)\varphi(b^{root}, \cdot)$ at $\overline t$ and to $\mu_k \varphi(b^*, \cdot) + (1-\mu_k)\varphi(b^{root}, \cdot)$ at $\underline t$; (9) $\mu_k, \lambda_k \in (0,1)$, $\lambda_1 < \lambda_2$, $\frac{\mu_1}{\lambda_1} < \frac{\mu_2-\mu_1}{\lambda_2-\lambda_1} < \frac{1-\mu_2}{1-\lambda_2}$; (10) every other $\tilde b$ with $b^{root} \subsetneq \tilde b \subsetneq b^*$ has such coefficients $(\lambda_{\tilde b}, \mu_{\tilde b})$ with $\mu_{\tilde b} > \frac{\mu_1}{\lambda_1}\lambda_{\tilde b}$, $\mu_{\tilde b} > \frac{1-\mu_2}{1-\lambda_2}\lambda_{\tilde b} + \frac{\mu_2-\lambda_2}{1-\lambda_2}$, $\lambda_{\tilde b} \ge \lambda_1$, $\mu_{\tilde b} \le \mu_2$.
--
--   **Formalization Note** $Q$ is any function with $Q(b) = 1 - F(t_b)$ for every non-empty $b$, where $t_b$ is the unique zero of $\varphi(b, \cdot)$ in $T$ (the paper presupposes that $t_b$ exists and is unique, p. 16); $Q(\emptyset)$ is undefined in the paper and unconstrained here. The argmax of $Q$ ranges over the non-empty bundles.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Definitions 3–5, pp. 15–16 (PDF pp. 17–18); §4.1, p. 19 (PDF p. 21); Appendix D.3, p. 39 (PDF p. 41)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- **Definition 3** (arXiv:2502.07863v4, §4, p. 15). A menu `{b₁, …, b_m} ∈ 2^B` is a **nested menu**
if there is a one-to-one `ρ` with `b_{ρ(1)} ⊆ ⋯ ⊆ b_{ρ(m)}`, i.e. (footnote 13) any two bundles of
the menu are ordered by set inclusion. -/
def IsNestedMenu {n : ℕ} (M : Finset (Bundle n)) : Prop :=
  IsChain (· ⊆ ·) (M : Set (Bundle n))

/-- **Definition 4** (arXiv:2502.07863v4, §4, p. 15). A menu `{b₁, …, b_m} ∈ 2^B` is a **tree menu** if
(1) there exists `i` such that `b_i ≠ ∅` and `b_i ⊆ b_j` for any `b_j ≠ ∅` (the root bundle), and
(2) there exist `k, l` such that `b_k ⊈ b_l` and `b_l ⊈ b_k`. -/
def IsTreeMenu {n : ℕ} (M : Finset (Bundle n)) : Prop :=
  (∃ r ∈ M, r ≠ ∅ ∧ ∀ b ∈ M, b ≠ ∅ → r ⊆ b) ∧ ∃ k ∈ M, ∃ l ∈ M, ¬ k ⊆ l ∧ ¬ l ⊆ k

/-- **Definition 5** (arXiv:2502.07863v4, §4.1, p. 16): the **sold-alone quantity**
`Q(b) = 1 − F(t_b)` of a bundle `b`, where `t_b ∈ T` satisfies `ϕ(b, t_b) = MR(b, 1 − F(t_b)) = 0`.

**Formalization Note** `Q` is a function on all bundles with `Q(b) = 1 − F(t_b)` for every non-empty
`b`, where `t_b` is *the* zero of `ϕ(b, ·)` in `T`: the definition presupposes that `t_b` exists and is
unique (p. 16: existence from (S2) and `ϕ(b, t̄) = v(b, t̄) > 0`, uniqueness under strict
single-crossing), so `IsSoldAloneQuantity` requires `ϕ(b, ·)` to have exactly one zero in `T` for
each `b ≠ ∅`. `Q(∅)` is undefined in the paper (`ϕ(∅, ·) ≡ 0`) and is left unconstrained. -/
def IsSoldAloneQuantity {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (Q : Bundle n → ℝ) : Prop :=
  ∀ b : Bundle n, b ≠ ∅ → ∃ tb ∈ typeSpace tlo thi, virtualValue tlo thi f v b tb = 0 ∧
    (∀ s ∈ typeSpace tlo thi, virtualValue tlo thi f v b s = 0 → s = tb) ∧ Q b = 1 - cdf tlo f tb

/-- **Root conditions 1 and 2 of Proposition 5** (arXiv:2502.07863v4, §4.1, p. 16) for `b^root`:
(1) `{b^root} = argmax_{b̃} Q(b̃)` (over the non-empty bundles, on which `Q` is defined), and
(2) for any `b` with `b ⊉ b^root`, `v(b, t̄) < v(b^root, t̄)`. -/
def RootConditions {n : ℕ} (thi : ℝ) (v : Bundle n → ℝ → ℝ) (Q : Bundle n → ℝ)
    (broot : Bundle n) : Prop :=
  (broot ≠ ∅ ∧ ∀ b : Bundle n, b ≠ ∅ → b ≠ broot → Q b < Q broot) ∧
    ∀ b : Bundle n, ¬ broot ⊆ b → v b thi < v broot thi

/-- **Least-favorite good** (arXiv:2502.07863v4, §4.1, p. 19). Good `i` is a least-favorite good
(relative to `b^root`) if `{i} = argmax_j v(b* \ {j}, t̄)` and
`{i} = argmin_{j : b^root ∪ {j} ≠ b^root} v(b^root ∪ {j}, t̄)` (both a unique maximizer / minimizer). -/
def IsLeastFavoriteGood {n : ℕ} (thi : ℝ) (v : Bundle n → ℝ → ℝ) (broot : Bundle n)
    (i : Fin n) : Prop :=
  (∀ j : Fin n, j ≠ i → v (Finset.univ \ {j}) thi < v (Finset.univ \ {i}) thi) ∧
    insert i broot ≠ broot ∧
    ∀ j : Fin n, insert j broot ≠ broot → j ≠ i → v (insert i broot) thi < v (insert j broot) thi

/-- **The branching condition** (arXiv:2502.07863v4, Appendix D.3, (8)–(10), p. 39) for the root
`b^root`, the grand bundle `b* = univ` and the good `i`, with `ϕ̄ = ϕ(·, t̄)` (`hi`) and
`ϕ̲ = ϕ(·, t̲)` (`lo`): there exist `λ₁, λ₂, µ₁, µ₂` such that
(8) `ϕ̄(b^root ∪ {i}) = λ₁ϕ̄(b*) + (1 − λ₁)ϕ̄(b^root)`, `ϕ̄(b* \ {i}) = λ₂ϕ̄(b*) + (1 − λ₂)ϕ̄(b^root)`,
`ϕ̲(b^root ∪ {i}) = µ₁ϕ̲(b*) + (1 − µ₁)ϕ̲(b^root)`, `ϕ̲(b* \ {i}) = µ₂ϕ̲(b*) + (1 − µ₂)ϕ̲(b^root)`;
(9) `µ_k, λ_k ∈ (0, 1)`, `λ₁ < λ₂`, `µ₁/λ₁ < (µ₂ − µ₁)/(λ₂ − λ₁) < (1 − µ₂)/(1 − λ₂)`;
(10) for any `b̃` with `b^root ⊊ b̃ ⊊ b*`, `b̃ ∉ {b^root ∪ {i}, b* \ {i}}`, there exist `λ_b̃, µ_b̃` with
`ϕ̄(b̃) = λ_b̃ ϕ̄(b*) + (1 − λ_b̃)ϕ̄(b^root)`, `ϕ̲(b̃) = µ_b̃ ϕ̲(b*) + (1 − µ_b̃)ϕ̲(b^root)` and
`µ_b̃ > (µ₁/λ₁)λ_b̃`, `µ_b̃ > ((1 − µ₂)/(1 − λ₂))λ_b̃ + (µ₂ − λ₂)/(1 − λ₂)`, `λ_b̃ ≥ λ₁`, `µ_b̃ ≤ µ₂`. -/
def BranchingCondition {n : ℕ} (hi lo : Bundle n → ℝ) (broot : Bundle n) (i : Fin n) : Prop :=
  ∃ l1 l2 m1 m2 : ℝ,
    -- (8)
    hi (insert i broot) = l1 * hi Finset.univ + (1 - l1) * hi broot ∧
    hi (Finset.univ \ {i}) = l2 * hi Finset.univ + (1 - l2) * hi broot ∧
    lo (insert i broot) = m1 * lo Finset.univ + (1 - m1) * lo broot ∧
    lo (Finset.univ \ {i}) = m2 * lo Finset.univ + (1 - m2) * lo broot ∧
    -- (9)
    (0 < m1 ∧ m1 < 1) ∧ (0 < m2 ∧ m2 < 1) ∧ (0 < l1 ∧ l1 < 1) ∧ (0 < l2 ∧ l2 < 1) ∧ l1 < l2 ∧
    m1 / l1 < (m2 - m1) / (l2 - l1) ∧ (m2 - m1) / (l2 - l1) < (1 - m2) / (1 - l2) ∧
    -- (10)
    ∀ bt : Bundle n, broot ⊂ bt → bt ⊂ Finset.univ → bt ≠ insert i broot →
      bt ≠ Finset.univ \ {i} →
      ∃ lb mb : ℝ, hi bt = lb * hi Finset.univ + (1 - lb) * hi broot ∧
        lo bt = mb * lo Finset.univ + (1 - mb) * lo broot ∧
        m1 / l1 * lb < mb ∧ (1 - m2) / (1 - l2) * lb + (m2 - l2) / (1 - l2) < mb ∧
        l1 ≤ lb ∧ mb ≤ m2

end ConstructiveBundling


