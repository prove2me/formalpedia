-- Prove2me | Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
-- name    : SignOpNorm_Basic
-- status  : Definition
-- author  : @mathandai2026
-- created : 2026-12-07T12:06:54.326844+00:00
-- url     : https://prove2.me/theorems/5db7c45f-0ded-55ac-8f22-d51f97290e0e
-- title:
--   Setting for $J(f)=\int_{-1}^1 \operatorname{sign}(x) f(x)\,dx$ on $C^k([-1,1])$
-- statement:
--   Throughout, $I=[-1,1]$ and all functions are real-valued. A function is encoded as $f:\mathbb R\to\mathbb R$; only its values on $I$ enter any of the definitions below.
--
--   1. **$C^k(I)$ (D1).** $f\in C^k(I)$ means that $f$ is $k$ times continuously differentiable on $I$, with one-sided derivatives at $\pm1$.
--   2. **Derivatives on $I$.** $f^{(j)}$ denotes the $j$-th iterated derivative of $f$ taken within $I$ (one-sided at the endpoints), with $f^{(0)}=f$.
--   3. **Norm (D2).** For $0\le j\le k$,
--   $$a_j(f)=\sup_{x\in I}|f^{(j)}(x)|,\qquad N_k(f)=\sum_{j=0}^{k}a_j(f).$$
--   For $f\in C^k(I)$ and $j\le k$ the supremum is a maximum.
--   4. **Functional (D3).** With $\operatorname{sign}(x)=1$ for $x>0$, $\operatorname{sign}(0)=0$, $\operatorname{sign}(x)=-1$ for $x<0$,
--   $$J(f)=\int_{-1}^{1}\operatorname{sign}(x)\,f(x)\,dx.$$
--   5. **Constants (D5).** $c_0=\sqrt3-1$, $b_0=1/\sqrt3$, $a_0=b_0c_0=1-1/\sqrt3$, $M=c_0^2=4-2\sqrt3$.
--   6. **Auxiliary objects (D6).** $h_f(x)=f(x)-f(-x)$ and $\Phi(a,b)=\int_0^1\min(2a,2bx)\,dx$.
--   7. **The constants of Theorem 1.** $M_0=2$, $M_1=4-2\sqrt3$, $M_k=\tfrac12$ for $k\ge2$.
--   8. **Quotient set (D4).** $Q_k=\{\,|J(f)|/N_k(f) : f\in C^k(I),\ f\not\equiv0\text{ on }I\,\}$; the operator norm $\|J\|_k$ is the least upper bound of $Q_k$.
--
--   These objects are shared by every statement of the mission.
--
--   **Formalization Note** $C^k(I)$ is `ContDiffOn ℝ k f (Set.Icc (-1) 1)`, derivatives are `iteratedDerivWithin j f (Set.Icc (-1) 1)`, $a_j(f)$ is an `sSup` over the image of $I$, and $J$ is an interval integral with `Real.sign`. "$f\ne0$" is always written as "$f(x)\ne0$ for some $x\in I$", because $f$ is defined on all of $\mathbb R$. The constant $a_0$ is `a0`; the quantity $a_0(f)$ is `supNormDeriv 0 f`.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Subsection 1.1, (D1)-(D6); Theorem 1 (constants M_k); (D4)

import Mathlib

/-!
# Integration against the sign function on `C^k([-1,1])` — basic definitions

Source: personal research note "Operator Norm of Integration Against the Sign Function on
`C^k([-1,1])`", §1.1, definitions (D1)–(D6).

Functions are encoded as `f : ℝ → ℝ`; only their values on `I = [-1,1]` matter.
-/

namespace SignOpNorm

open Set

/-- The interval `I = [-1, 1]`. -/
abbrev I : Set ℝ := Set.Icc (-1) 1

/-- (D1) `f ∈ C^k(I)`: `f` is `k` times continuously differentiable on `[-1,1]`
(one-sided derivatives at the endpoints). -/
def IsCk (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (k : WithTop ℕ∞) f I

/-- The `j`-th derivative `f^{(j)}` of `f` on `I`, taken within `I`
(so one-sided at `±1`). `iderivI 0 f = f`. -/
noncomputable def iderivI (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin j f I

/-- (D2) `a_j(f) = max_{x ∈ I} |f^{(j)}(x)|`, written as a supremum over `I`. -/
noncomputable def supNormDeriv (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x => |iderivI j f x|) '' I)

/-- (D2) The norm `N_k(f) = ∑_{j=0}^{k} a_j(f)` on `C^k(I)`. -/
noncomputable def normCk (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), supNormDeriv j f

/-- (D3) The functional `J(f) = ∫_{-1}^{1} sign(x) f(x) dx`, with `sign 0 = 0`. -/
noncomputable def J (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, Real.sign x * f x

/-- (D5) `c₀ = √3 - 1`. -/
noncomputable def c0 : ℝ := Real.sqrt 3 - 1

/-- (D5) `b₀ = 1/√3`. -/
noncomputable def b0 : ℝ := 1 / Real.sqrt 3

/-- (D5) `a₀ = b₀ c₀ = 1 - 1/√3` (a constant, not to be confused with `a_0(f)`). -/
noncomputable def a0 : ℝ := b0 * c0

/-- (D5) `M = c₀² = 4 - 2√3`. -/
noncomputable def M : ℝ := c0 ^ 2

/-- (D6) `h_f(x) = f(x) - f(-x)` (used for `x ∈ [0,1]`). -/
def hfun (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (-x)

/-- (D6) `Φ(a,b) = ∫_0^1 min(2a, 2bx) dx`. -/
noncomputable def Phi (a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, min (2 * a) (2 * b * x)

/-- Theorem 1: the constants `M_0 = 2`, `M_1 = 4 - 2√3`, `M_k = 1/2` for `k ≥ 2`. -/
noncomputable def Mk : ℕ → ℝ
  | 0 => 2
  | 1 => 4 - 2 * Real.sqrt 3
  | _ + 2 => 1 / 2

/-- (D4) The set of quotients `|J(f)| / N_k(f)` over `f ∈ C^k(I)` with `f ≠ 0` on `I`;
the operator norm `‖J‖_k` is its least upper bound. -/
def quotientSet (k : ℕ) : Set ℝ :=
  {q | ∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧ q = |J f| / normCk k f}

end SignOpNorm


