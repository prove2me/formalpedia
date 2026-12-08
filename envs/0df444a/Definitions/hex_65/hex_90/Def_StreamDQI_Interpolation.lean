-- Prove2me | Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation
-- name    : StreamDQI_Interpolation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:41.617499+00:00
-- url     : https://prove2.me/theorems/6590ee56-02a5-5f00-b744-f7c3f0aaf225
-- title:
--   Appendix C objects: F_{Q,P}, total Y-degree, tail weight, Λ_R, weighted vectors, the rectangular monomial space of Lemma C.4 and spans of monomials
-- statement:
--   $\mathbb F_q[X,Y_0,\dots,Y_r]$ is `MvPolynomial (Option (Fin (r+1))) (ZMod q)` (`none` is $X$, `some j` is $Y_j$).
--
--   - $F_{Q,P}(X)=Q(X,P(X),P^{(1)}(X),\dots,P^{(r)}(X))$ with Hasse derivatives (p. 38).
--   - For a monomial $X^aY_0^{b_0}\cdots Y_r^{b_r}$: total $Y$-degree $\sum_jb_j$; tail weight $\omega=\sum_{k>\ell}(k-\ell)b_k$ (p. 38). The total $Y$-degree of $Q$ is the largest over its support.
--   - $\omega(v)=\sum_{j=1}^{R-1}jv_j$ and $|v|=\sum_jv_j$ for $v\in\mathbb Z_{\ge0}^{R-1}$; $\Lambda_R(w)=\#\{v:\omega(v)\le w\}$, and $0$ for $w<0$ (p. 38). `lambdaSet R w` is the finite set counted by $\Lambda_R(w)$.
--   - The space of Lemma C.4 (p. 40): the span of $X^{d_X}\prod_{j=0}^{\ell}Y_j^{e_j}Y^v$ with $v\in T\subseteq\mathbb Z_{\ge0}^{r-\ell}$, integers $0\le e_j\le s$, $0\le d_X<(K-1)s$, $Y^v=\prod_{j=\ell+1}^rY_j^{v_j}$.
--   - `monoSpan`: the span of a finite set of monomials (Lemma C.2).
--
--   **Formalization Note** The tail coordinate $t$ of $v\in\mathbb Z_{\ge0}^{r-\ell}$ is the exponent of $Y_{\ell+1+t}$.
-- source:
--   arXiv:2610.01902v2, Appendix C, pp. 37-40

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

open Polynomial

namespace StreamDQI

/-! Objects of the hidden-derivative interpolation of Appendix C
(arXiv:2610.01902v2, Appendix C, pp. 37-40).

The ring `𝔽_q[X, Y_0, …, Y_r]` is `MvPolynomial (Option (Fin (r + 1))) (ZMod q)`: the variable
`none` is `X` and `some j` is `Y_j`. Monomials are finitely supported exponent vectors
`m : Option (Fin (r + 1)) →₀ ℕ`. All derivatives are Hasse derivatives (`Polynomial.hasseDeriv`). -/

/-- The variables `X, Y_0, …, Y_r` of `𝔽_q[X, Y_0, …, Y_r]` (Appendix C, p. 38). -/
abbrev IVar (r : ℕ) : Type := Option (Fin (r + 1))

/-- The specialization `F_{Q,P}(X) = Q(X, P(X), P^{(1)}(X), …, P^{(r)}(X)) ∈ 𝔽_q[X]`
(Appendix C, Step 2, p. 38), with `P^{(j)}` the `j`-th Hasse derivative. -/
noncomputable def specialize {q r : ℕ} (P : (ZMod q)[X]) (Q : MvPolynomial (IVar r) (ZMod q)) :
    (ZMod q)[X] :=
  MvPolynomial.aeval (fun v : IVar r => Option.elim v X (fun j => hasseDeriv (j : ℕ) P)) Q

/-- The total `Y`-degree `∑_j b_j` of a monomial `X^a Y_0^{b_0} ⋯ Y_r^{b_r}` (p. 39). -/
def monoYDeg {r : ℕ} (m : IVar r →₀ ℕ) : ℕ := ∑ j : Fin (r + 1), m (some j)

/-- The tail weight `ω = ∑_{k > ℓ} (k − ℓ) b_k` of a monomial `X^a Y_0^{b_0} ⋯ Y_r^{b_r}`
(p. 38; truncated subtraction makes the terms with `k ≤ ℓ` vanish). -/
def monoTailWt {r : ℕ} (ℓ : ℕ) (m : IVar r →₀ ℕ) : ℕ := ∑ k : Fin (r + 1), ((k : ℕ) - ℓ) * m (some k)

/-- The total `Y`-degree of a polynomial `Q`: the largest total `Y`-degree of a monomial in its
support (`0` for `Q = 0`) (Lemma C.4 (1), p. 40). -/
def totalYDeg {r q : ℕ} (Q : MvPolynomial (IVar r) (ZMod q)) : ℕ :=
  Q.support.sup monoYDeg

/-- The weight `ω(v) = ∑_{j=1}^{R−1} j v_j` of a tail vector `v ∈ ℤ_{≥0}^{R−1}` (p. 38; the Lean
coordinate `j : Fin (R − 1)` is the paper's index `j + 1`). -/
def tailWeight {R : ℕ} (v : Fin (R - 1) → ℕ) : ℕ := ∑ j : Fin (R - 1), ((j : ℕ) + 1) * v j

/-- `|v| = ∑_j v_j` for a nonnegative integer multi-index (p. 38). -/
def absV {m : ℕ} (v : Fin m → ℕ) : ℕ := ∑ j, v j

/-- The vectors counted by `Λ_R(w)` for `w ≥ 0`: `{v ∈ ℤ_{≥0}^{R−1} : ∑_{j=1}^{R−1} j v_j ≤ w}`
(p. 38). Every such `v` has `v_j ≤ w`, so filtering the box `{0, …, w}^{R−1}` is exact. -/
def lambdaSet (R w : ℕ) : Finset (Fin (R - 1) → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (w + 1)).filter fun v => tailWeight v ≤ w

/-- `Λ_R(w) = #{v ∈ ℤ_{≥0}^{R−1} : ∑_{j=1}^{R−1} j v_j ≤ w}`, and `Λ_R(w) = 0` for `w < 0`
(p. 38). -/
def LambdaR (R : ℕ) (w : ℤ) : ℕ :=
  if w < 0 then 0 else (lambdaSet R w.toNat).card

/-- The variable `Y_j` for `j ≤ r` (and `1` for an out-of-range index, which never occurs under
the hypothesis `ℓ ≤ r` of Lemma C.4). -/
noncomputable def Yvar {q : ℕ} (r j : ℕ) : MvPolynomial (IVar r) (ZMod q) :=
  if h : j < r + 1 then MvPolynomial.X (some ⟨j, h⟩) else 1

/-- The monomial `X^{d} ∏_{j=0}^{ℓ} Y_j^{e_j} Y^v` with `Y^v = ∏_{j=ℓ+1}^{r} Y_j^{v_j}` of Lemma C.4
(p. 40); the tail coordinate `t : Fin (r − ℓ)` is the exponent of `Y_{ℓ+1+t}`. -/
noncomputable def monoC4 {q : ℕ} (r ℓ d : ℕ) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ) :
    MvPolynomial (IVar r) (ZMod q) :=
  MvPolynomial.X none ^ d * (∏ j : Fin (ℓ + 1), Yvar r (j : ℕ) ^ e j) *
    ∏ t : Fin (r - ℓ), Yvar r (ℓ + 1 + (t : ℕ)) ^ v t

/-- The rectangular monomial space `Q` of Lemma C.4 (p. 40): the span of the monomials
`X^{d_X} ∏_{j=0}^{ℓ} Y_j^{e_j} Y^v` with `v ∈ T`, integers `0 ≤ e_j ≤ s` and `0 ≤ d_X < (K − 1)s`. -/
noncomputable def rectSpace (q : ℕ) (r ℓ K : ℕ) (s : ℝ) (T : Finset (Fin (r - ℓ) → ℕ)) :
    Submodule (ZMod q) (MvPolynomial (IVar r) (ZMod q)) :=
  Submodule.span (ZMod q)
    {Q | ∃ (d : ℕ) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ), v ∈ T ∧ (∀ j, (e j : ℝ) ≤ s) ∧
      (d : ℝ) < ((K : ℝ) - 1) * s ∧ Q = monoC4 r ℓ d e v}

/-- The span of a finite set of monomials (Lemma C.2, p. 39). -/
noncomputable def monoSpan (q r : ℕ) (Ms : Finset (IVar r →₀ ℕ)) :
    Submodule (ZMod q) (MvPolynomial (IVar r) (ZMod q)) :=
  Submodule.span (ZMod q) ((fun m => MvPolynomial.monomial m (1 : ZMod q)) '' (Ms : Set _))

end StreamDQI


