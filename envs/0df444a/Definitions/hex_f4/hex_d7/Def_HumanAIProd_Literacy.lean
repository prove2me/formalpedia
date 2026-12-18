-- Prove2me | Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy
-- name    : HumanAIProd_Literacy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:07.528144+00:00
-- url     : https://prove2.me/theorems/f4d7ed3c-dd1d-5125-b936-5cdbd426b120
-- title:
--   AI literacy: posteriors (Definition 5.1), e⋆_v, π(μ, ā, q, S), ω, s̃ and Condition 5.3
-- statement:
--   Section 5 (pp. 17–19), with $h(s,a)=s+a$; the production function $p$ and the cost slope $\gamma$ are parameters (Section 5 fixes $p(x)=\min(1,\beta x)$; Appendix D.1 uses a general concave $p$).
--   - Posteriors (Definition 5.1): $q_{\bar a}(s)=\frac{qv(s)}{qv(s)+(1-q)(1-v(s))}$, $q_0(s)=\frac{q(1-v(s))}{q(1-v(s))+(1-q)v(s)}$; signal probabilities $P(\hat a=\bar a|s)=qv(s)+(1-q)(1-v(s))$, $P(\hat a=0|s)=q(1-v(s))+(1-q)v(s)$ (each posterior's denominator is its signal probability, so a $0/0$ posterior always has weight $0$).
--   - Expected effort and productivity: $e^\star_v(s,\bar a,q)=P(\hat a=\bar a|s)\,e^\star(s,\bar a,q_{\bar a}(s))+P(\hat a=0|s)\,e^\star(s,\bar a,q_0(s))$, and $p^\star_v$ likewise. `piV` is $\pi(\mu,\bar a,q,S)$ from (2) with up-rates $\lambda(e^\star_v(s_k,\bar a,q))$.
--   - $\omega=(\beta-\gamma)-q\beta$, $K=\frac{q}{1-q}\frac{\gamma}{\beta-\gamma}$; the crossing level is $K/(K+1)$ if $\omega<0$ and $1/(K+1)$ if $\omega\ge0$. `IsCritSkill v β γ q s̃`: $\tilde s$ is the least $s\ge0$ with $v(s)\ge$ that level (the crossing point $v^{-1}(\cdot)$; when the level is not reached, $v^{-1}=\infty$ (footnote 11) and no $\tilde s$ exists).
--   - **Condition 5.3** (p. 19): $\tilde s$ is finite and either (a) $\omega<0$ and $\tilde s<1/\beta$, or (b) $\omega\ge0$, $q<1/2$ and $(1-2q)v(\tilde s)+q<(1/\beta-\tilde s)(1-2q)v'(\tilde s)$ — the paper's $\tilde s<\frac1\beta-\frac{(1-2q)v(\tilde s)+q}{(1-2q)v'(\tilde s)}$ multiplied out (false when $v'(\tilde s)=0$).
--   - `IsAccuracy v`: $v(s)\in[1/2,1]$ on $[0,\infty)$, increasing (strictly), concave, differentiable, $v(0)=1/2$. `IsAccuracyWeak`: the same with weakly increasing $v$ (Lemmas D.4–D.5). `NonMonotonic f`: $f$ is neither weakly increasing nor weakly decreasing on $[0,\infty)$.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Section 5, Definition 5.1 (p. 17), ω and s̃ (p. 18), Condition 5.3 (p. 19)

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

/-!
# AI literacy: the Bayesian signal follower (Section 5, Appendix D)

Aouad, Lykouris and Zhong, arXiv:2605.11350v2, Definition 5.1 and the Section 5 model (p. 17),
`ω`, `s̃` (p. 18) and Condition 5.3 (p. 19). Throughout Section 5 and Appendix D the interaction is
`h(s, a) = s + a`; the production function `p` and the cost slope `γ` are parameters (Section 5
fixes `p(x) = min(1, βx)`; Appendix D.1 uses a general concave `p`).
-/

namespace HumanAIProd

open Set

/-- Definition 5.1, p. 17: the posterior reliability after the signal `â = ā`,
`q_ā(s) = q v(s) / (q v(s) + (1 − q)(1 − v(s)))`. -/
noncomputable def postA (v : ℝ → ℝ) (q s : ℝ) : ℝ :=
  q * v s / (q * v s + (1 - q) * (1 - v s))

/-- Definition 5.1, p. 17: the posterior reliability after the signal `â = 0`,
`q₀(s) = q (1 − v(s)) / (q (1 − v(s)) + (1 − q) v(s))`. -/
noncomputable def post0 (v : ℝ → ℝ) (q s : ℝ) : ℝ :=
  q * (1 - v s) / (q * (1 - v s) + (1 - q) * v s)

/-- p. 17: `P(â = ā | s) = q v(s) + (1 − q)(1 − v(s))`. -/
noncomputable def sigA (v : ℝ → ℝ) (q s : ℝ) : ℝ := q * v s + (1 - q) * (1 - v s)

/-- p. 17: `P(â = 0 | s) = q (1 − v(s)) + (1 − q) v(s)`. -/
noncomputable def sig0 (v : ℝ → ℝ) (q s : ℝ) : ℝ := q * (1 - v s) + (1 - q) * v s

/-- p. 17: the expected effort of a Bayesian signal follower (with `h(s, a) = s + a`),
`e⋆_v(s, ā, q) = P(â = ā|s) e⋆(s, ā, q_ā(s)) + P(â = 0|s) e⋆(s, ā, q₀(s))`. -/
noncomputable def effortV (p : ℝ → ℝ) (γ : ℝ) (v : ℝ → ℝ) (s abar q : ℝ) : ℝ :=
  sigA v q s * effort p (fun s a => s + a) γ s abar (postA v q s) +
    sig0 v q s * effort p (fun s a => s + a) γ s abar (post0 v q s)

/-- p. 17: the expected productivity of a Bayesian signal follower,
`p⋆_v(s, ā, q) = P(â = ā|s) p⋆(s, ā, q_ā(s)) + P(â = 0|s) p⋆(s, ā, q₀(s))`. -/
noncomputable def prodV (p : ℝ → ℝ) (γ : ℝ) (v : ℝ → ℝ) (s abar q : ℝ) : ℝ :=
  sigA v q s * pstar p (fun s a => s + a) γ s abar (postA v q s) +
    sig0 v q s * pstar p (fun s a => s + a) γ s abar (post0 v q s)

/-- p. 17 and Equation (2): the steady state `π(μ, ā, q, S)` with up-rates `λ(e⋆_v(s_k, ā, q))`
and down-rate `μ`. -/
noncomputable def piV (p : ℝ → ℝ) (γ : ℝ) (v lam : ℝ → ℝ) (μ abar q : ℝ) (N : ℕ) (s : ℕ → ℝ) :
    ℕ → ℝ :=
  stationary N (fun i => lam (effortV p γ v (s i) abar q)) μ

/-- p. 18: the marginal return gap `ω = (β − γ) − qβ`. -/
def omega (β γ q : ℝ) : ℝ := (β - γ) - q * β

/-- p. 18: `K = (q/(1 − q)) (γ/(β − γ))`. -/
noncomputable def Kconst (β γ q : ℝ) : ℝ := q / (1 - q) * (γ / (β - γ))

/-- p. 18: the accuracy level at which the posterior crosses `(β − γ)/β`:
`K/(K + 1)` if `ω < 0` and `1/(K + 1)` if `ω ≥ 0`. -/
noncomputable def critLevel (β γ q : ℝ) : ℝ :=
  if omega β γ q < 0 then Kconst β γ q / (Kconst β γ q + 1) else 1 / (Kconst β γ q + 1)

/-- The critical skill `s̃ = v⁻¹(critLevel)` of p. 18 is finite and equals `st`: `st` is the least
`s ≥ 0` with `v(s) ≥ critLevel` (the crossing point; footnote 11: `v⁻¹(y) = ∞` when `y` is not
achieved, in which case no `st` satisfies this). -/
def IsCritSkill (v : ℝ → ℝ) (β γ q st : ℝ) : Prop :=
  IsLeast {s : ℝ | 0 ≤ s ∧ critLevel β γ q ≤ v s} st

/-- Condition 5.3, p. 19: `s̃ < 1/β − ((1 − 2q)v(s̃) + q)/((1 − 2q)v'(s̃)) · 𝟙(ω ≥ 0)`, and either
(a) `ω < 0` or (b) `ω ≥ 0` and `q < 1/2`. The critical skill must be finite, and in case (b) the
quotient is multiplied out: `(1 − 2q)v(s̃) + q < (1/β − s̃)(1 − 2q)v'(s̃)` (which fails when
`v'(s̃) = 0`, as the quotient form intends). -/
def Condition53 (v : ℝ → ℝ) (β γ q : ℝ) : Prop :=
  ∃ st, IsCritSkill v β γ q st ∧
    ((omega β γ q < 0 ∧ st < 1 / β) ∨
      (0 ≤ omega β γ q ∧ q < 1 / 2 ∧
        (1 - 2 * q) * v st + q < (1 / β - st) * ((1 - 2 * q) * deriv v st)))

/-- Section 5 (p. 17): the verification accuracy `v(s) ∈ [1/2, 1]` is increasing (strictly),
concave and differentiable with `v(0) = 1/2`. -/
structure IsAccuracy (v : ℝ → ℝ) : Prop where
  range : ∀ s, 0 ≤ s → 1 / 2 ≤ v s ∧ v s ≤ 1
  mono : StrictMonoOn v (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) v
  diff : Differentiable ℝ v
  zero : v 0 = 1 / 2

/-- Lemmas D.4–D.5 (pp. 42–43): `v(s) ∈ [1/2, 1]` is (weakly) increasing, concave and
differentiable with `v(0) = 1/2`. -/
structure IsAccuracyWeak (v : ℝ → ℝ) : Prop where
  range : ∀ s, 0 ≤ s → 1 / 2 ≤ v s ∧ v s ≤ 1
  mono : MonotoneOn v (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) v
  diff : Differentiable ℝ v
  zero : v 0 = 1 / 2

/-- "Non-monotonic in `s`" (Lemmas 5.4, 5.6, D.4, D.5): neither (weakly) increasing nor (weakly)
decreasing on `[0, ∞)`. -/
def NonMonotonic (f : ℝ → ℝ) : Prop := ¬ MonotoneOn f (Ici 0) ∧ ¬ AntitoneOn f (Ici 0)

end HumanAIProd


