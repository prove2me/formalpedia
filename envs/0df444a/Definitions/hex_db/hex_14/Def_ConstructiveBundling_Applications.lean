-- Prove2me | Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications
-- name    : ConstructiveBundling_Applications
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:46.054068+00:00
-- url     : https://prove2.me/theorems/db14af27-a998-5a05-acd3-2abd8ddbeb17
-- title:
--   Additive values, quality-index form, expected utility property, union quantity condition (5.2), strict quasi-concavity
-- statement:
--   - **Additive values:** $v(b,t) = \sum_{i \in b} v(\{i\}, t)$ for all $b$ and $t \in T$.
--   - **Expected utility property** of $g : \Delta(B) \to \mathbb R$: $g(a) = \sum_b a_b\, g(b)$.
--   - **Quality-index form:** $v(b,t) = g_1(b) x(t) + g_2(b) + y(t)$.
--   - **Union quantity condition (5.2):** $Q(b_1 \cup b_2) \ge \min\{Q(b_1), Q(b_2)\}$ for all $b_1, b_2$.
--   - **Strict quasi-concavity** of $z$ on $S$: $z(\lambda x + (1-\lambda)y) > \min\{z(x), z(y)\}$ for $x \ne y$ in $S$ and $\lambda \in (0,1)$.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, §3.3, p. 14 (PDF p. 16); §5.1, p. 20 (PDF p. 22); §5.2, pp. 22–23 (PDF pp. 24–25)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- **Additive values** (arXiv:2502.07863v4, §5.1, p. 20): for a generic `b = {i₁, …, i_j}`,
`v(b, t) = ∑_{k=1}^{j} v({i_k}, t)` for all `t ∈ T`. -/
def IsAdditive {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b : Bundle n, ∀ t ∈ typeSpace tlo thi, v b t = ∑ i ∈ b, v {i} t

/-- The **expected utility property** of `g : ∆(B) → ℝ` (arXiv:2502.07863v4, §3.3, p. 14):
`g(a) = E_{b∼a}[g(b)] = ∑_b a_b g(b)` for every `a ∈ ∆(B)`. -/
def HasExpectedUtilityProperty {n : ℕ} (g : (Bundle n → ℝ) → ℝ) : Prop :=
  ∀ a ∈ stdSimplex ℝ (Bundle n), g a = ∑ b, a b * g (pointMass b)

/-- The **quality-index form** (arXiv:2502.07863v4, §3.3, p. 14): `v(b, t) = g₁(b)x(t) + g₂(b) + y(t)`
for every bundle `b` and `t ∈ T`, with `g₁, g₂ : ∆(B) → ℝ` (evaluated at deterministic bundles, i.e.
at their point masses) and `x, y : T → ℝ`. -/
def IsQualityIndex {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) (g1 g2 : (Bundle n → ℝ) → ℝ)
    (x y : ℝ → ℝ) : Prop :=
  ∀ b : Bundle n, ∀ t ∈ typeSpace tlo thi, v b t = g1 (pointMass b) * x t + g2 (pointMass b) + y t

/-- **The union quantity condition (5.2)** (arXiv:2502.07863v4, §5.2, p. 23): for any `b₁, b₂ ∈ B`,
`Q(b₁ ∪ b₂) ≥ min{Q(b₁), Q(b₂)}`. -/
def UnionQuantityCondition {n : ℕ} (Q : Bundle n → ℝ) : Prop :=
  ∀ b1 b2 : Bundle n, min (Q b1) (Q b2) ≤ Q (b1 ∪ b2)

/-- **Strict quasi-concavity** on a set `S ⊆ ℝ` (used in arXiv:2502.07863v4, Proposition 7, p. 22):
for all `x ≠ y` in `S` and `λ ∈ (0, 1)`, `z(λx + (1 − λ)y) > min{z(x), z(y)}`. -/
def StrictQuasiconcaveOn (S : Set ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ lam : ℝ, 0 < lam → lam < 1 →
    min (z x) (z y) < z (lam * x + (1 - lam) * y)

end ConstructiveBundling


