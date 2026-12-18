-- Prove2me | Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
-- name    : HumanAIProd_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:35.476489+00:00
-- url     : https://prove2.me/theorems/b5e49f24-3dd7-5a4e-8850-259f01ab6c57
-- title:
--   Human–AI productivity model: effort, x⋆, steady state (2), P(a) (3), I_m, Δ_m, A_{k,m}, H_m, μ̄₂
-- statement:
--   The model of Sections 2–3 (pp. 5–11) with Appendices B.5, B.7 and C.6.
--
--   **Primitives.** Skill $s\ge0$, effort $e\ge0$, AI assistance $a\ge0$; input $x=e+h(s,a)$. A *production function* $p$ (`IsProductionFn p γ`) is nonnegative, weakly increasing and concave on $[0,\infty)$, twice differentiable, and satisfies $\limsup_{x\to\infty}p(x)/x<\gamma$ (written: $p(x)\le cx$ for large $x$, some $c<\gamma$). The interaction $h$ (`IsInteraction`) is $\ge0$, increasing (strictly) in $s$ and in $a$ on $[0,\infty)$ and differentiable in each argument. A transition function $\lambda$ (`IsTransition`) is positive, increasing, concave and differentiable. `IsFactor` is the hypothesis on $b,w_1,w_2$ in $h=b(s)+w_1(s)w_2(a)$: $\ge0$, increasing, differentiable. A skill set (`IsSkillSet N s`) is $N\ge1$ and $0\le s_1<\dots<s_N$ (indices $1..N$ of $s:\mathbb N\to\mathbb R$). Functions are given on $\mathbb R$; shape conditions are imposed on $[0,\infty)$.
--
--   **Effort.** Every arg max is the largest maximizer over $[0,\infty)$ (footnote 1): `largestMaximizer f` $=\sup\{e\ge0:\ f(e')\le f(e)\ \forall e'\ge0\}$. The critical level is $x^\star=\arg\max_{x\ge0}p(x)-\gamma x$. Basic model (4): $e^\star(s,a)=\arg\max_{e\ge0}p(e+h(s,a))-\gamma e$, $p^\star(s,a)=p(e^\star+h(s,a))$. Unreliable AI (1): $e^\star(s,\bar a,q)=\arg\max_{e\ge0}q\,p(e+h(s,\bar a))+(1-q)p(e+h(s,0))-\gamma e$ and $p^\star(s,\bar a,q)=q\,p(e^\star+h(s,\bar a))+(1-q)p(e^\star+h(s,0))$.
--
--   **Steady state.** For up-rates $r_i$ and down-rate $\mu$, Equation (2): $\pi_k=\prod_{i<k}(r_i/\mu)\,/\sum_{j=1}^N\prod_{i<j}(r_i/\mu)$ (`stationary`). Section 3 uses $r_i=\lambda(e^\star(s_i,a))$ (`piSS`), and $P(a)=\sum_k\pi_k(a)p^\star(s_k,a)$ (Equation (3), `prodSS`). Definition 2.2: $\pi$ is unimodal if some $k\in[N]$ has $\pi_1\le\dots\le\pi_k\ge\dots\ge\pi_N$, multimodal otherwise.
--
--   **Section 3 objects.** $I_m$ (`Imid`): $I_0=\{a\ge0:x^\star\le h(s_1,a)\}$, $I_N=\{a\ge0:h(s_N,a)<x^\star\}$, $I_m=\{a\ge0:h(s_m,a)<x^\star\le h(s_{m+1},a)\}$ — the paper's $[(g(s_{m+1}))^+,(g(s_m))^+)$ with $h(s,g(s))=x^\star$. `IsGEnd h x⋆ s g₀`: $g_0\ge0$, $h(s,g_0)=x^\star$. The semi-elasticity gap (Definition 3.1), at $g_0=g(s_m)$ and with next skill $t=s_{m+1}$:
--   $$\Delta_m=\sum_{j=1}^m\frac{-\frac{d}{da}\lambda(x^\star-h(s_j,a))|_{g_0}}{\lambda(x^\star-h(s_j,g_0))}-\frac{\frac{d}{da}p(h(t,a))|_{g_0}}{p(h(t,g_0))-p(x^\star)};$$
--   `GapPos`/`GapNeg` say that $g(s_m)$ exists, $p(h(s_{m+1},g_0))-p(x^\star)>0$ (footnote 5) and $\Delta_m>0$ / $<0$. `IncThenDec f I`: some $\tau\in I$ with a point of $I$ left of $\tau$, $f$ strictly increasing on $I\cap(-\infty,\tau]$ and strictly decreasing on $I\cap[\tau,\infty)$. $A_{k,m}(a)=1/\prod_{i=k}^m\lambda(x^\star-h(s_i,a))$, $B_{k,m}=\lambda(0)^{k-m-1}$, $D(a)=\sum_{k\le m}A_{k,m}/\mu^{k-1}+\sum_{k>m}B_{k,m}/\mu^{k-1}$, and `derivFormula` is the right-hand side of Lemma 3.4. `Hfun` is $H_m$ of Appendix B.5 in the division-free form of p. 32, $H_m=\big(\sum_{k\le m}\frac{A_{k,m}}{\mu^{k-1}}\sum_{j=k}^m\frac{\lambda'(x^\star-h(s_j,a))w_1(s_j)}{\lambda(x^\star-h(s_j,a))}\big)/D(a)$, equal to the paper's $(\sum_k A'_{k,m}/\mu^{k-1}/w_2'(a))/D(a)$ where $w_2'(a)\ne0$. `mubar2` is $\bar\mu_2$ of p. 11 at $g_1=g(s_1)$.
--
--   **Appendices.** B.7: with exogenous rates $\lambda_k$, $E(a)=\sum_k\pi_ke^\star(s_k,a)$, $P(a)=\sum_k\pi_kp^\star(s_k,a)$. C.6: $e_{\rm full}=q\,e^\star(s,\bar a)+(1-q)e^\star(s,0)$, $p_{\rm full}=q\,p^\star(s,\bar a)+(1-q)p^\star(s,0)$. `twoSkills s₁ s₂` is the two-state skill set.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Section 2 (pp. 5–7, footnote 1, Equations (1)–(4), Definition 2.2), Section 3 (pp. 8–11, Definition 3.1, I_m, A_{k,m}, B_{k,m}, μ̄₂), Appendix B.5 (p. 31), B.7 (p. 34), C.6 (p. 40)

import Mathlib

/-!
# Human–AI productivity model: Sections 2–3 and Appendices B.7, C.6

Aouad, Lykouris and Zhong, *Human-AI Productivity Paradoxes: Modeling the Interplay of Skill,
Effort, and AI Assistance*, arXiv:2605.11350v2, Section 2 (pp. 5–7), Section 3 (pp. 8–11),
Appendix B.5 (p. 31), Appendix B.7 (p. 34) and Appendix C.6 (p. 40).

Conventions.
* Functions of a skill `s ≥ 0`, effort `e ≥ 0`, input `x ≥ 0` or AI level `a ≥ 0` are given as
  functions `ℝ → ℝ` (or `ℝ → ℝ → ℝ`); their shape (sign, monotonicity, concavity) is required on
  `[0, ∞)` only, while differentiability is required on `ℝ`, so that `deriv` at a point `≥ 0` is
  the paper's derivative (one-sided at `0`).
* Skill sets `S = (s₁ < ⋯ < s_N)` are `N ≥ 1` and `s : ℕ → ℝ`, used at the indices `1, …, N`.
* Every `arg max` is the largest maximizer (footnote 1, p. 6), `largestMaximizer`.
-/

namespace HumanAIProd

open Set Filter

/-- Footnote 1, p. 6: the **largest maximizer** of `f` over `[0, ∞)`, i.e. the supremum of the
set of maximizers `{e ≥ 0 | ∀ e' ≥ 0, f e' ≤ f e}`. (Under the hypotheses of every result of the
paper this set is nonempty and compact; on an empty or unbounded set `sSup` returns `0`.) -/
noncomputable def largestMaximizer (f : ℝ → ℝ) : ℝ :=
  sSup {e : ℝ | 0 ≤ e ∧ ∀ e' : ℝ, 0 ≤ e' → f e' ≤ f e}

/-- Section 2 (p. 5) together with the growth assumption of p. 7: `p(x) ≥ 0` is (weakly)
increasing, (weakly) concave, continuous and twice differentiable, and
`limsup_{x→∞} p(x)/x < γ`, encoded as `p x ≤ c x` eventually for some `c < γ`. -/
structure IsProductionFn (p : ℝ → ℝ) (γ : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ p x
  mono : MonotoneOn p (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) p
  diff : Differentiable ℝ p
  diff2 : Differentiable ℝ (deriv p)
  growth : ∃ c < γ, ∀ᶠ x in atTop, p x ≤ c * x

/-- Section 2 (p. 5): the skill–AI interaction `h(s, a) ≥ 0` is increasing (strictly, the paper's
"increasing" as opposed to "(weakly) increasing") and differentiable in `s` and in `a`. -/
structure IsInteraction (h : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ s a, 0 ≤ s → 0 ≤ a → 0 ≤ h s a
  mono_s : ∀ a, 0 ≤ a → StrictMonoOn (fun s => h s a) (Ici 0)
  mono_a : ∀ s, 0 ≤ s → StrictMonoOn (h s) (Ici 0)
  diff_s : ∀ a, Differentiable ℝ (fun s => h s a)
  diff_a : ∀ s, Differentiable ℝ (h s)

/-- Section 2.1 (p. 5): the transition function `λ(·) > 0` is increasing, (weakly) concave and
differentiable. -/
structure IsTransition (lam : ℝ → ℝ) : Prop where
  pos : ∀ e, 0 ≤ e → 0 < lam e
  mono : StrictMonoOn lam (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) lam
  diff : Differentiable ℝ lam

/-- Theorem 1 (p. 9): a factor `b`, `w₁` or `w₂` of `h(s, a) = b(s) + w₁(s) w₂(a)` is
nonnegative, (weakly) increasing and differentiable. Weak monotonicity is the paper's reading here:
p. 9 says the specification includes the linear substitution `ω₁s + ω₂a` (constant `w₁`) and the
Cobb–Douglas `s^{ω₁}a^{ω₂}` (`b = 0`); strict increase of `h` itself is `IsInteraction`. -/
structure IsFactor (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  mono : MonotoneOn f (Ici 0)
  diff : Differentiable ℝ f

/-- The class `𝒮` of skill sets (p. 5): `N ≥ 1` states `0 ≤ s₁ < s₂ < ⋯ < s_N`. -/
def IsSkillSet (N : ℕ) (s : ℕ → ℝ) : Prop :=
  1 ≤ N ∧ 0 ≤ s 1 ∧ ∀ i, 1 ≤ i → i < N → s i < s (i + 1)

/-- The critical level `x⋆` (p. 7): the largest maximizer of `p(x) − γx` over `x ≥ 0`. -/
noncomputable def xstar (p : ℝ → ℝ) (γ : ℝ) : ℝ :=
  largestMaximizer (fun x => p x - γ * x)

/-- Basic model (4), p. 7: `e⋆(s, a) = arg max_{e ≥ 0} p(e + h(s, a)) − γe`. -/
noncomputable def effort1 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s a : ℝ) : ℝ :=
  largestMaximizer (fun e => p (e + h s a) - γ * e)

/-- Basic model (4), p. 7: `p⋆(s, a) = p(e⋆(s, a) + h(s, a))`. -/
noncomputable def pstar1 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s a : ℝ) : ℝ :=
  p (effort1 p h γ s a + h s a)

/-- Unreliable AI (1), p. 6: `e⋆(s, ā, q) = arg max_{e ≥ 0} q p(e + h(s, ā)) + (1 − q) p(e + h(s, 0)) − γe`. -/
noncomputable def effort (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) : ℝ :=
  largestMaximizer (fun e => q * p (e + h s abar) + (1 - q) * p (e + h s 0) - γ * e)

/-- Unreliable AI, p. 6: `p⋆(s, ā, q) = q p(e⋆ + h(s, ā)) + (1 − q) p(e⋆ + h(s, 0))`. -/
noncomputable def pstar (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) : ℝ :=
  q * p (effort p h γ s abar q + h s abar) + (1 - q) * p (effort p h γ s abar q + h s 0)

/-- Equation (2), p. 6: the steady state of the birth–death chain on states `1, …, N` with
up-rate `r i` at state `i` and down-rate `μ`:
`π_k = π₁ ∏_{i<k} r_i/μ`, `π₁ = 1/(1 + ∑_{k=2}^N ∏_{i<k} r_i/μ)` (empty product `= 1`). -/
noncomputable def stationary (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.Ico 1 k, r i / μ) / ∑ j ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Ico 1 j, r i / μ

/-- Definition 2.2, p. 7: `π = (π₁, …, π_N)` is unimodal if some `k ∈ [N]` has
`π₁ ≤ ⋯ ≤ π_k` and `π_k ≥ ⋯ ≥ π_N`. -/
def IsUnimodal (N : ℕ) (π : ℕ → ℝ) : Prop :=
  ∃ k ∈ Finset.Icc 1 N, (∀ i ∈ Finset.Ico 1 k, π i ≤ π (i + 1)) ∧
    (∀ i ∈ Finset.Ico k N, π (i + 1) ≤ π i)

/-- Definition 2.2, p. 7: multimodal means not unimodal. -/
def IsMultimodal (N : ℕ) (π : ℕ → ℝ) : Prop := ¬ IsUnimodal N π

/-- Section 3 (p. 8): the steady state `π_k(a)` under full reliability (`q = 1`), with up-rates
`λ(e⋆(s_i, a))` and down-rate `μ` (Equation (2)). -/
noncomputable def piSS (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  stationary N (fun i => lam (effort1 p h γ (s i) a)) μ k

/-- Equation (3), p. 7, under full reliability (Section 3): `P(a) = ∑_k π_k(a) p⋆(s_k, a)`. -/
noncomputable def prodSS (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, piSS p h γ lam μ N s a k * pstar1 p h γ (s k) a

/-- The adjacent intervals `I_m`, p. 9: `I₀ = [(g(s₁))⁺, ∞)`, `I_N = [0, (g(s_N))⁺)` and
`I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺)` for `m ∈ [N − 1]`, where `h(s, g(s)) = x⋆`. Encoded without `g`:
`a ≥ 0` lies in `[(g(s))⁺, ∞)` iff `x⋆ ≤ h(s, a)` (and the interval is empty when `h(s, ·)`
never reaches `x⋆`, i.e. `g(s) = +∞`). -/
def Imid (h : ℝ → ℝ → ℝ) (xs : ℝ) (N : ℕ) (s : ℕ → ℝ) (m : ℕ) : Set ℝ :=
  if m = 0 then {a | 0 ≤ a ∧ xs ≤ h (s 1) a}
  else if m = N then {a | 0 ≤ a ∧ h (s N) a < xs}
  else {a | 0 ≤ a ∧ h (s m) a < xs ∧ xs ≤ h (s (m + 1)) a}

/-- `g₀ = g(s)` (p. 8): a nonnegative AI level with `h(s, g₀) = x⋆`. -/
def IsGEnd (h : ℝ → ℝ → ℝ) (xs s g0 : ℝ) : Prop := 0 ≤ g0 ∧ h s g0 = xs

/-- Definition 3.1, p. 8: the semi-elasticity gap `Δ_m`, evaluated at `a = g₀ = g(s_m)`, with the
next skill `s_{m+1}` passed as `t`:
`Δ_m = ∑_{j=1}^m (−d/da λ(x⋆ − h(s_j, a)))/λ(x⋆ − h(s_j, g₀)) − (d/da p(h(t, a)))/(p(h(t, g₀)) − p(x⋆))`. -/
noncomputable def deltaGap (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs : ℝ) (s : ℕ → ℝ)
    (m : ℕ) (t g0 : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 m, -(deriv (fun a => lam (xs - h (s j) a)) g0) / lam (xs - h (s j) g0))
    - deriv (fun a => p (h t a)) g0 / (p (h t g0) - p xs)

/-- `Δ_m > 0` (Definition 3.1 and footnote 5, p. 8): `g₀ = g(s_m)` exists, the productivity gap
`p(h(t, g₀)) − p(x⋆)` in the denominator (and logarithm) of `Δ_m` is positive, and `Δ_m > 0`. -/
def GapPos (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs : ℝ) (s : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    Prop :=
  ∃ g0, IsGEnd h xs (s m) g0 ∧ 0 < p (h t g0) - p xs ∧ 0 < deltaGap p h lam xs s m t g0

/-- `Δ_m < 0`, with the same definedness conditions as `GapPos`. -/
def GapNeg (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs : ℝ) (s : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    Prop :=
  ∃ g0, IsGEnd h xs (s m) g0 ∧ 0 < p (h t g0) - p xs ∧ deltaGap p h lam xs s m t g0 < 0

/-- Increasing-then-decreasing on `I` (Theorem 1, Lemma 3.5, Proposition 3.6): there is a turning
point `τ ∈ I` with a nondegenerate increasing phase (some point of `I` lies left of `τ`), `f`
strictly increasing on `I ∩ (−∞, τ]` and strictly decreasing on `I ∩ [τ, ∞)`. -/
def IncThenDec (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ τ ∈ I, (∃ a ∈ I, a < τ) ∧ StrictMonoOn f {a | a ∈ I ∧ a ≤ τ} ∧
    StrictAntiOn f {a | a ∈ I ∧ τ ≤ a}

/-- Section 3.2, p. 10: `A_{k,m}(a) = 1/∏_{i=k}^m λ(x⋆ − h(s_i, a))` for `k ∈ [m]`. -/
noncomputable def Acoef (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs : ℝ) (s : ℕ → ℝ) (k m : ℕ) (a : ℝ) :
    ℝ :=
  1 / ∏ i ∈ Finset.Icc k m, lam (xs - h (s i) a)

/-- Section 3.2, p. 10: `B_{k,m} = λ(0)^{k−m−1}` for `k ∈ [N] \ [m]`. -/
noncomputable def Bcoef (lam : ℝ → ℝ) (k m : ℕ) : ℝ := lam 0 ^ (k - m - 1)

/-- The common denominator of Lemma 3.4 (p. 10):
`D(a) = ∑_{k=1}^m A_{k,m}(a)/μ^{k−1} + ∑_{k=m+1}^N B_{k,m}/μ^{k−1}`. -/
noncomputable def Dden (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (m : ℕ)
    (a : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, Acoef h lam xs s k m a / μ ^ (k - 1)) +
    ∑ k ∈ Finset.Icc (m + 1) N, Bcoef lam k m / μ ^ (k - 1)

/-- The right-hand side of Lemma 3.4 (p. 10):
`D(a)⁻² [(∑_{k>m} B_{k,m}/μ^{k−1} d/da p(h(s_k, a))) D(a)
  − (∑_{k>m} B_{k,m}/μ^{k−1} (p(h(s_k, a)) − p(x⋆))) (∑_{k≤m} A'_{k,m}(a)/μ^{k−1})]`. -/
noncomputable def derivFormula (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  1 / (Dden h lam xs μ N s m a) ^ 2 *
    ((∑ k ∈ Finset.Icc (m + 1) N, Bcoef lam k m / μ ^ (k - 1) * deriv (fun b => p (h (s k) b)) a)
        * Dden h lam xs μ N s m a
      - (∑ k ∈ Finset.Icc (m + 1) N, Bcoef lam k m / μ ^ (k - 1) * (p (h (s k) a) - p xs))
        * ∑ k ∈ Finset.Icc 1 m, deriv (Acoef h lam xs s k m) a / μ ^ (k - 1))

/-- The auxiliary function `H_m` of Appendix B.5 (p. 31), for `h(s, a) = b(s) + w₁(s) w₂(a)`, in the
form of the second display of p. 32, which contains no division by `w₂'(a)`:
`H_m(a) = (∑_{k=1}^m Ā_{k,m}(a) ∑_{j=k}^m λ'(x⋆ − h(s_j, a)) w₁(s_j)/λ(x⋆ − h(s_j, a))) / D(a)`
with `Ā_{k,m} = A_{k,m}/μ^{k−1}`. It equals the paper's
`(∑_k A'_{k,m}(a)/μ^{k−1} / w₂'(a)) / D(a)` wherever `w₂'(a) ≠ 0`. -/
noncomputable def Hfun (h : ℝ → ℝ → ℝ) (w1 lam : ℝ → ℝ) (xs μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (m : ℕ)
    (a : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, Acoef h lam xs s k m a / μ ^ (k - 1) *
      ∑ j ∈ Finset.Icc k m, deriv lam (xs - h (s j) a) * w1 (s j) / lam (xs - h (s j) a))
    / Dden h lam xs μ N s m a

/-- The threshold `μ̄₂` of p. 11 (two states), with `g₁ = g(s₁)`:
`μ̄₂ = λ(0)² p'(h(s₂, g₁)) r / (λ'(0)(p(h(s₂, g₁)) − p(x⋆)) − λ(0) p'(h(s₂, g₁)) r)`,
`r = h_a(s₂, g₁)/h_a(s₁, g₁)`. -/
noncomputable def mubar2 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (xs s1 s2 g1 : ℝ) : ℝ :=
  let r := deriv (h s2) g1 / deriv (h s1) g1
  lam 0 ^ 2 * deriv p (h s2 g1) * r /
    (deriv lam 0 * (p (h s2 g1) - p xs) - lam 0 * deriv p (h s2 g1) * r)

/-- The two-state skill set `(s₁, s₂)` as a sequence (`s 1 = s₁`, `s k = s₂` otherwise). -/
def twoSkills (s1 s2 : ℝ) : ℕ → ℝ := fun k => if k = 1 then s1 else s2

/-- Appendix B.7, p. 34: steady-state effort `E(a) = ∑_k π_k e⋆(s_k, a)` with exogenous rates
`λ_k`, `π_k` given by (2). -/
noncomputable def effortExo (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lamk : ℕ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, stationary N lamk μ k * effort1 p h γ (s k) a

/-- Appendix B.7, p. 34: steady-state productivity `P(a) = ∑_k π_k p(e⋆(s_k, a) + h(s_k, a))`
with exogenous rates. -/
noncomputable def prodExo (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lamk : ℕ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, stationary N lamk μ k * pstar1 p h γ (s k) a

/-- Appendix C.6, p. 40: full-adaptation effort `e_full(s, ā, q) = q e⋆(s, ā) + (1 − q) e⋆(s, 0)`. -/
noncomputable def effortFull (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) : ℝ :=
  q * effort1 p h γ s abar + (1 - q) * effort1 p h γ s 0

/-- Appendix C.6, p. 40: full-adaptation productivity
`p_full(s, ā, q) = q p(e⋆(s, ā) + h(s, ā)) + (1 − q) p(e⋆(s, 0) + h(s, 0))`. -/
noncomputable def prodFull (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) : ℝ :=
  q * pstar1 p h γ s abar + (1 - q) * pstar1 p h γ s 0

end HumanAIProd


