-- Prove2me | Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
-- name    : ConstructiveBundling_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:13.327628+00:00
-- url     : https://prove2.me/theorems/e0706ff3-4f6d-5243-bbc7-93a4d70c1082
-- title:
--   Bundles, lotteries, type distribution, virtual value $\varphi$, standing assumptions (S1), (S2)
-- statement:
--   There are $n$ goods $\{1,\dots,n\}$; bundles are $b \in B = 2^{\{1,\dots,n\}}$, with the empty bundle $\emptyset$ and the grand bundle $b^* = \{1,\dots,n\}$. A stochastic bundle (lottery) $a \in \Delta(B)$ is a probability vector on $B$; the point mass on $b$ is identified with $b$. The type $t$ lies in $T = [\underline t, \overline t]$ ($\underline t < \overline t$) and has a continuous, positive density $f$ on $T$ with cdf $F(t) = \int_{\underline t}^t f$. The value $v(b,t)$ is continuously differentiable in $t$, with $v(\emptyset, t) = 0$, and $v(a,t) = \sum_b a_b v(b,t)$.
--
--   The **virtual value** is
--   $$\varphi(b,t) = v(b,t) - \frac{1-F(t)}{f(t)}\, v_t(b,t), \qquad \varphi(a,t) = \sum_b a_b\, \varphi(b,t).$$
--
--   The standing assumptions of Section 2 are: **(S1)** for any $b \ne b'$ there is $t \in T$ with $\varphi(b,t) \ne \varphi(b',t)$; **(S2)** $\max_{b \ne \emptyset} \varphi(b, \underline t) < 0 = \varphi(\emptyset, \underline t)$.
--
--   **Formalization Note** Goods are `Fin n`, bundles `Finset (Fin n)`, lotteries weight vectors in `stdSimplex`. The derivative $v_t$ is taken within the closed interval $T$ (one-sided at the endpoints), so $\varphi(b, \overline t) = v(b, \overline t)$. `Standing` bundles the density, the value-function conditions, (S1) and (S2).
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, §2, pp. 5–6 (PDF pp. 7–8)

import Mathlib

namespace ConstructiveBundling

/-- **Bundles** (Feng, *A Constructive Characterization of Optimal Bundling*, arXiv:2502.07863v4,
§2, p. 5): the goods are `{1, …, n}`, encoded as `Fin n`, and a bundle is a subset of the goods;
`B = 2^{1,…,n}` is the type `Finset (Fin n)`. The empty bundle is `∅` and the grand bundle
`b* = {1, …, n}` is `Finset.univ`. A **stochastic bundle** (lottery) `a ∈ ∆(B)` is a weight vector
`a : Bundle n → ℝ` in `stdSimplex ℝ (Bundle n)`; `a b` is the weight `a_b` on bundle `b`. -/
abbrev Bundle (n : ℕ) := Finset (Fin n)

/-- The deterministic bundle `b` seen as a lottery: the point mass `δ_b ∈ ∆(B)`. -/
def pointMass {n : ℕ} (b : Bundle n) : Bundle n → ℝ :=
  fun b' => if b' = b then 1 else 0

/-- The type space `T = [t̲, t̄]` (arXiv:2502.07863v4, §2, p. 5). -/
abbrev typeSpace (tlo thi : ℝ) : Set ℝ := Set.Icc tlo thi

/-- The **type distribution** (arXiv:2502.07863v4, §2, p. 5): the type `t` is distributed on
`T = [t̲, t̄]` (`t̲ < t̄`) according to a cdf `F` with a continuous, positive density `f` on `T`.
`f` is a probability density on `T`: `∫_{t̲}^{t̄} f = 1`. -/
def IsTypeDensity (tlo thi : ℝ) (f : ℝ → ℝ) : Prop :=
  tlo < thi ∧ ContinuousOn f (typeSpace tlo thi) ∧ (∀ t ∈ typeSpace tlo thi, 0 < f t) ∧
    ∫ t in tlo..thi, f t = 1

/-- The cdf `F(t) = ∫_{t̲}^{t} f` of the type distribution (arXiv:2502.07863v4, §2, p. 5). -/
noncomputable def cdf (tlo : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in tlo..t, f s

/-- The consumer's **value function** on deterministic bundles (arXiv:2502.07863v4, §2, pp. 5–6):
`v(b, ·)` is continuously differentiable in `t` on `T` for every bundle `b`, and the outside option
is the empty bundle, `v(∅, t) := 0` for every `t ∈ T` (the right-hand side of (IR), p. 6). -/
def IsValuation {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  (∀ t ∈ typeSpace tlo thi, v ∅ t = 0) ∧ ∀ b, ContDiffOn ℝ 1 (v b) (typeSpace tlo thi)

/-- The value of a lottery, `v(a, t) = E_{b∼a}[v(b, t)] = ∑_b a_b v(b, t)`
(arXiv:2502.07863v4, §2, p. 5 and footnote 2). -/
def lotteryValue {n : ℕ} (v : Bundle n → ℝ → ℝ) (a : Bundle n → ℝ) (t : ℝ) : ℝ :=
  ∑ b, a b * v b t

/-- The **virtual value function** (arXiv:2502.07863v4, §2, p. 6):
`ϕ(b, t) := v(b, t) − (1 − F(t)) / f(t) · v_t(b, t)`, with `v_t(b, t) = ∂v(b, t)/∂t`.

**Formalization Note** The derivative is taken within the closed interval `T` (`derivWithin`, so
one-sided at the endpoints `t̲`, `t̄`); `v(b, ·)` is `C¹` on `T`. At `t̄`, `1 − F(t̄) = 0`, so
`ϕ(b, t̄) = v(b, t̄)`. `ϕ` depends on the density `f`, which is a parameter, so results that quantify
over all type distributions vary `f`. -/
noncomputable def virtualValue {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (b : Bundle n) (t : ℝ) : ℝ :=
  v b t - (1 - cdf tlo f t) / f t * derivWithin (v b) (typeSpace tlo thi) t

/-- The virtual value of a lottery, `ϕ(a, t) = ∑_b a_b ϕ(b, t)` (arXiv:2502.07863v4, footnote 2,
p. 6). -/
noncomputable def lotteryVirtualValue {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (a : Bundle n → ℝ) (t : ℝ) : ℝ :=
  ∑ b, a b * virtualValue tlo thi f v b t

/-- **(S1)** Distinct virtual values (arXiv:2502.07863v4, §2, p. 6): "no two different bundles have
the same virtual value functions, i.e., for any `b ≠ b′`, there exists `t ∈ T` such that
`ϕ(b, t) ≠ ϕ(b′, t)`". -/
def DistinctVirtualValues {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b b' : Bundle n, b ≠ b' →
    ∃ t ∈ typeSpace tlo thi, virtualValue tlo thi f v b t ≠ virtualValue tlo thi f v b' t

/-- **(S2)** Negative virtual values at the lowest type (arXiv:2502.07863v4, §2, p. 6):
`max_{b ≠ ∅} ϕ(b, t̲) < 0 = ϕ(∅, t̲)`, i.e. every non-empty bundle has a negative virtual value at
`t̲`. (For `n = 0` there is no non-empty bundle and the condition is empty.) -/
def NegativeAtBottom {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b : Bundle n, b ≠ ∅ → virtualValue tlo thi f v b tlo < 0

/-- The **standing assumptions of Section 2** (arXiv:2502.07863v4, §2, pp. 5–6), in force for every
result of the paper: the type distribution has a continuous positive density on `T = [t̲, t̄]`
with `t̲ < t̄`; `v` is `C¹` in `t` with `v(∅, ·) = 0`; (S1) distinct bundles have distinct virtual
value functions; (S2) every non-empty bundle has a negative virtual value at `t̲`. -/
def Standing {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  IsTypeDensity tlo thi f ∧ IsValuation tlo thi v ∧ DistinctVirtualValues tlo thi f v ∧
    NegativeAtBottom tlo thi f v

end ConstructiveBundling


