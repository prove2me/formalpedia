-- Prove2me | Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance
-- name    : ConstructiveBundling_Dominance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:47.033599+00:00
-- url     : https://prove2.me/theorems/c8a1b77b-1244-5d64-9098-280a79e18795
-- title:
--   Very weak dominance (Definition 1) and (never) strict best responses (Definition 2)
-- statement:
--   **Definition 1.** A lottery $a \in \Delta(B)$ is **very weakly dominated** if there is $a' \in \Delta(B)$, $a' \ne a$, with $\varphi(a,t) \le \varphi(a',t)$ for all $t \in T$. It is very weakly dominated **by a convex combination of** the bundles of $M$ if such an $a'$ exists that is supported on $M$.
--
--   **Definition 2.** A bundle $b$ is a **never strict best response** if for every $t \in T$ some $b' \ne b$ has $\varphi(b,t) \le \varphi(b',t)$; it is a **strict best response** if for some $t'$, $\varphi(b,t') > \varphi(\tilde b, t')$ for every $\tilde b \ne b$.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Definitions 1–2, pp. 8–9 (PDF pp. 10–11)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- **Definition 1** (arXiv:2502.07863v4, §3.2, p. 8). A stochastic bundle `a ∈ ∆(B)` is **very weakly
dominated** if there exists `a′ ∈ ∆(B)`, `a′ ≠ a`, such that `ϕ(a, t) ≤ ϕ(a′, t)` for any `t ∈ T`.
A deterministic bundle `b` is very weakly dominated when its point mass is. -/
def VeryWeaklyDominated {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (a : Bundle n → ℝ) : Prop :=
  ∃ a' ∈ stdSimplex ℝ (Bundle n), a' ≠ a ∧
    ∀ t ∈ typeSpace tlo thi,
      lotteryVirtualValue tlo thi f v a t ≤ lotteryVirtualValue tlo thi f v a' t

/-- `a` is **very weakly dominated by a convex combination of the bundles of `M`**
(arXiv:2502.07863v4, Proposition 2, Lemmas 2 and 4): there is a lottery `a′ ∈ ∆(B)` supported on
`M` (`a′_b = 0` for `b ∉ M`), `a′ ≠ a`, with `ϕ(a, t) ≤ ϕ(a′, t)` for every `t ∈ T`. -/
def VeryWeaklyDominatedBy {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) (a : Bundle n → ℝ) : Prop :=
  ∃ a' ∈ stdSimplex ℝ (Bundle n), (∀ b ∉ M, a' b = 0) ∧ a' ≠ a ∧
    ∀ t ∈ typeSpace tlo thi,
      lotteryVirtualValue tlo thi f v a t ≤ lotteryVirtualValue tlo thi f v a' t

/-- **Definition 2** (arXiv:2502.07863v4, §3.2, p. 9). A bundle `b ∈ B` is a **never strict best
response** if for any `t ∈ T` there exists `b′ ∈ B`, `b′ ≠ b`, such that `ϕ(b, t) ≤ ϕ(b′, t)`. -/
def NeverStrictBestResponse {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (b : Bundle n) : Prop :=
  ∀ t ∈ typeSpace tlo thi, ∃ b' : Bundle n, b' ≠ b ∧
    virtualValue tlo thi f v b t ≤ virtualValue tlo thi f v b' t

/-- **Definition 2** (arXiv:2502.07863v4, §3.2, p. 9). A bundle `b ∈ B` is a **strict best response**
if there exists `t′ ∈ T` such that `ϕ(b, t′) > ϕ(b̃, t′)` for any `b̃ ≠ b`. -/
def StrictBestResponse {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (b : Bundle n) : Prop :=
  ∃ t ∈ typeSpace tlo thi, ∀ b' : Bundle n, b' ≠ b →
    virtualValue tlo thi f v b' t < virtualValue tlo thi f v b t

end ConstructiveBundling


