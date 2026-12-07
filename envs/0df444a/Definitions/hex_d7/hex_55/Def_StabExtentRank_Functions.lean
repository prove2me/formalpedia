-- Prove2me | Definitions.hex_d7.hex_55.Def_StabExtentRank_Functions
-- name    : StabExtentRank_Functions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:24.823021+00:00
-- url     : https://prove2.me/theorems/d75599b7-ea55-52f0-8435-95a03a9a6ccf
-- title:
--   Normalized function norms on $\mathbb F_2^n$, quadratic-phase rank $R_2$, $\mathrm{AND}_n$ and $Q(n)$
-- statement:
--   For $f,g:\mathbb F_2^n\to\mathbb C$ (Section 2.4) the normalized inner product and norms are
--   $$\langle f,g\rangle=2^{-n}\sum_x\overline{f(x)}g(x),\qquad\|f\|_2=\sqrt{\langle f,f\rangle},\qquad\|f\|_\infty=\max_x|f(x)|,$$
--   and $\operatorname{supp}f=\{x:f(x)\ne0\}$.
--
--   **Quadratic-phase rank** (Definition 5.3). A Boolean multilinear polynomial of degree at most two over $\mathbb F_2$ is $q(x)=c_0+\sum_ia_ix_i+\sum_{i<j}b_{ij}x_ix_j$. The quadratic-phase rank of $f$ is
--   $$R_2(f)=\min\Big\{k: f=\sum_{j=1}^kc_j(-1)^{q_j},\ c_j\in\mathbb C,\ \deg q_j\le2\Big\}.$$
--   With $\mathrm{AND}_n(x)=\prod_ix_i$ (equal to $1$ at the all-ones input and $0$ elsewhere), $Q(n)=R_2(\mathrm{AND}_n)$.
--
--   These are the objects of the Boolean-function consequences of Section 5.
--
--   **Formalization Note** The constant term $c_0$ only changes the sign of a phase and could be absorbed into $c_j$; including it does not change $R_2$.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Section 2.4, p. 10; Definition 5.3, p. 18

import Mathlib

/-!
Functions on `𝔽₂^n` in Sinha and Lovitz, *Improved bounds on stabilizer extent and Clifford rank*
(arXiv:2610.06819v1): the normalized function norms of Section 2.4 (p. 10) and the quadratic-phase
rank `R_2`, `AND_n` and `Q(n)` of Definition 5.3 (p. 18).
-/

open scoped ComplexConjugate

namespace StabExtentRank

variable {n : ℕ}

/-- The normalized inner product `⟨f, g⟩ = 2^{-n} ∑ₓ conj(f x) g x` on functions `𝔽₂^n → ℂ`
(Section 2.4). -/
noncomputable def fnInner (f g : (Fin n → ZMod 2) → ℂ) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x, conj (f x) * g x

/-- The normalized norm `‖f‖₂ = √⟨f, f⟩ = (2^{-n} ∑ₓ |f x|²)^{1/2}` (Section 2.4). -/
noncomputable def fnNorm2 (f : (Fin n → ZMod 2) → ℂ) : ℝ :=
  Real.sqrt (((2 : ℝ) ^ n)⁻¹ * ∑ x, ‖f x‖ ^ 2)

/-- The sup norm `‖f‖_∞ = maxₓ |f x|` (Section 2.4). -/
noncomputable def fnNormInf (f : (Fin n → ZMod 2) → ℂ) : ℝ := ⨆ x, ‖f x‖

open Classical in
/-- The support `supp f = {x : f x ≠ 0}` (Section 2.4). -/
noncomputable def fnSupp (f : (Fin n → ZMod 2) → ℂ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x => f x ≠ 0

/-- A Boolean multilinear polynomial of degree at most two over `𝔽₂`,
`q(x) = c₀ + ∑ᵢ aᵢ xᵢ + ∑_{i<j} b_{ij} xᵢ xⱼ`. -/
structure QuadPoly (n : ℕ) where
  /-- the constant term -/
  c0 : ZMod 2
  /-- the linear coefficients -/
  a : Fin n → ZMod 2
  /-- the quadratic coefficients (only `i < j` is used) -/
  b : Fin n → Fin n → ZMod 2

/-- Evaluation of a quadratic polynomial at `x ∈ 𝔽₂^n`. -/
def QuadPoly.eval (q : QuadPoly n) (x : Fin n → ZMod 2) : ZMod 2 :=
  q.c0 + ∑ i, q.a i * x i + ∑ i, ∑ j, if i < j then q.b i j * x i * x j else 0

/-- The quadratic phase `(-1)^{q(x)}`. -/
def QuadPoly.phase (q : QuadPoly n) (x : Fin n → ZMod 2) : ℂ :=
  if q.eval x = 0 then 1 else -1

/-- The quadratic-phase rank `R_2(f)` (Definition 5.3, eq. (5.2)): the least `k` such that
`f = ∑_{j ≤ k} cⱼ (-1)^{qⱼ}` with complex `cⱼ` and polynomials `qⱼ` of degree at most two. -/
noncomputable def quadRank (f : (Fin n → ZMod 2) → ℂ) : ℕ :=
  sInf {k : ℕ | ∃ (c : Fin k → ℂ) (q : Fin k → QuadPoly n), f = fun x => ∑ j, c j * (q j).phase x}

/-- `AND_n(x) = ∏ᵢ xᵢ`: `1` at the all-ones input and `0` elsewhere (Definition 5.3). -/
def andFn (n : ℕ) (x : Fin n → ZMod 2) : ℂ := ∏ i, ((x i).val : ℂ)

/-- `Q(n) = R_2(AND_n)` (Definition 5.3). -/
noncomputable def quadRankAnd (n : ℕ) : ℕ := quadRank (andFn n)

end StabExtentRank


