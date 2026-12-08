-- Prove2me | Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
-- name    : NoLowDegTest_ReedMuller
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:42:04.627719+00:00
-- url     : https://prove2.me/theorems/4590f52e-a6a1-5510-a530-df3b0966ac13
-- title:
--   Reduced polynomials $\mathcal P_{m,d,q}$, $\mathrm{RM}_q[m,d]$, $E_x$, $\mathrm{punc}_A$, $I_d(A)$, $h_d(A)$, $\mathrm{cl}_d(A)$, $E_q(m,d)$, $\sim_d$ and Hamming weight
-- statement:
--   Points of $\mathbb F_q^m$ are $x=(x_1,\dots,x_m)$; functions $\mathbb F_q^m\to\mathbb F_q$ are also words of $\mathbb F_q^{q^m}$ (error patterns).
--
--   - $x^\alpha=\prod_ix_i^{\alpha_i}$ for $\alpha\in\{0,\dots,q-1\}^m$; $\mathcal M_{m,d,q}=\{\alpha:|\alpha|=\sum\alpha_i\le d\}$; $\mathcal P_{m,d,q}=\mathrm{span}_{\mathbb F_q}\{x^\alpha:\alpha\in\mathcal M_{m,d,q}\}$ (p. 25).
--   - $\mathrm{RM}_q[m,d]$ is $\mathcal P_{m,d,q}$ viewed as a code in $\mathbb F_q^{\mathbb F_q^m}$ (pp. 4, 6). The degree is an integer; a negative degree gives the zero code.
--   - $D_{d,q}(r)$ is the published `rmCount q r d`.
--   - $E_x(f)=f(x)$ on $\mathcal P_{m,d,q}$; $\mathrm{punc}_A(f)=f|_A$; $I_d(A)=\ker\mathrm{punc}_A$; $h_d(A)=\mathrm{rk}\,\mathrm{punc}_A$; $\mathrm{cl}_d(A)=\{x:f(x)=0\ \forall f\in I_d(A)\}$ (p. 26).
--   - $E_q(m,d)$: rows indexed by $\mathcal M_{m,d,q}$, columns by $u\in\mathbb F_q^m$, entry $u^\alpha$; the $u$-th column $(g(u))_g$ is a column of $U^d$ (p. 28).
--   - $e\sim_de'$ iff $\sum_xe(x)f(x)=\sum_xe'(x)f(x)$ for all $f\in\mathcal P_{m,d,q}$ (Def. 5.10).
--   - $\mathrm{wt}(e)=|\{x:e(x)\ne0\}|$.
--
--   **Formalization Note** The integer degree lets statements write $\mathrm{RM}_q[m,m(q-1)-(2d+2)]$ without truncated subtraction. Definitions 5.2-5.3 (support of a code, generalized Hamming weights) appear only inside the proof of Lemma 5.8 and are not formalized.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Section 1.2, p. 6; Section 5, pp. 25-28

import Mathlib
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix

/-!
Reduced polynomials, `q`-ary Reed–Muller codes and the coding objects of Section 5 of Alrabiah,
Arunachalam, Grewal and Wright, *No low-degree tests for quantum states* (arXiv:2608.00265v1),
pp. 6, 16, 25-28.

Points of `F_q^m` are `Fin m → ZMod q`; a function `F_q^m → F_q` (equivalently a word of
`F_q^{F_q^m}`, an "error pattern") is `(Fin m → ZMod q) → ZMod q`. The number of monomials
`D_{d,q}(r)` is the published `TwoFoldOPI.Supplement.rmCount q r d`.
-/

namespace NoLowDegTest

/-- The reduced monomial `x^α = ∏_i x_i^{α_i}`, `α ∈ {0, …, q−1}^m` (p. 25), as a function
`F_q^m → F_q` (with `0^0 = 1`). -/
def monomial {m q : ℕ} (α : Fin m → Fin q) : (Fin m → ZMod q) → ZMod q :=
  fun x => ∏ i, x i ^ (α i : ℕ)

/-- The exponent vectors `α ∈ {0, …, q−1}^m` of total degree `|α| = α_1 + ⋯ + α_m ≤ d` (p. 25),
i.e. the monomial basis `M_{m,d,q}`; the degree `d` is an integer (a negative degree gives no
monomial). -/
abbrev Monos (m q : ℕ) (d : ℤ) : Type :=
  {α : Fin m → Fin q // ((∑ i, (α i : ℕ) : ℕ) : ℤ) ≤ d}

/-- `P_{m,d,q} = span_{F_q}{x^α : α ∈ {0, …, q−1}^m, |α| ≤ d}` (p. 25), a space of functions
`F_q^m → F_q`; for an integer `d < 0` it is `0`. -/
def polySpace (m q : ℕ) (d : ℤ) : Submodule (ZMod q) ((Fin m → ZMod q) → ZMod q) :=
  Submodule.span (ZMod q) (Set.range fun α : Monos m q d => monomial α.1)

/-- The `m`-variate degree-`d` Reed–Muller code `RM_q[m, d] ⊆ F_q^{F_q^m}` (pp. 4, 6, 25): the
evaluation vectors of the polynomials of `P_{m,d,q}`, i.e. the same space of functions. The degree
is an integer so that `RM_q[m, m(q−1) − (2d+2)]` needs no truncated subtraction; a negative degree
gives the zero code. -/
abbrev RM (q m : ℕ) (d : ℤ) : Submodule (ZMod q) ((Fin m → ZMod q) → ZMod q) :=
  polySpace m q d

/-- The evaluation functional `E_x : P_{m,d,q} → F_q`, `E_x(f) = f(x)` (p. 25). -/
def evalE (m q : ℕ) (d : ℤ) (x : Fin m → ZMod q) : Module.Dual (ZMod q) (polySpace m q d) :=
  (LinearMap.proj x).comp (polySpace m q d).subtype

/-- The puncturing map `punc_A : P_{m,d,q} → F_q^A`, `f ↦ f|_A` (p. 26). -/
def punc (m q : ℕ) (d : ℤ) (A : Set (Fin m → ZMod q)) :
    polySpace m q d →ₗ[ZMod q] (A → ZMod q) :=
  LinearMap.pi fun a : A => evalE m q d a

/-- `I_d(A) = ker punc_A = {f ∈ P_{m,d,q} : f(a) = 0 for all a ∈ A}` (p. 26). -/
def vanIdeal (m q : ℕ) (d : ℤ) (A : Set (Fin m → ZMod q)) : Submodule (ZMod q) (polySpace m q d) :=
  LinearMap.ker (punc m q d A)

/-- `h_d(A) = rk(punc_A)` (p. 26). -/
noncomputable def hdim (m q : ℕ) (d : ℤ) (A : Set (Fin m → ZMod q)) : ℕ :=
  Module.finrank (ZMod q) (LinearMap.range (punc m q d A))

/-- The closure `cl_d(A) = {x ∈ F_q^m : f(x) = 0 for every f ∈ I_d(A)}` (p. 26). -/
def clD (m q : ℕ) (d : ℤ) (A : Set (Fin m → ZMod q)) : Set (Fin m → ZMod q) :=
  {x | ∀ f ∈ vanIdeal m q d A, (f : (Fin m → ZMod q) → ZMod q) x = 0}

/-- The matrix `E_q(m, d)` (p. 28): rows indexed by the monomial basis `M_{m,d,q}`, columns by the
points `u ∈ F_q^m`, entry `g(u)`; its `u`-th column `(g(u))_g` represents `E_u` in the monomial
basis (p. 25). It is the generator matrix of `RM_q[m, d]` and the parity-check matrix of
`RM_q[m, m(q−1) − d − 1]`. -/
def EMat (m q : ℕ) (d : ℤ) : Matrix (Monos m q d) (Fin m → ZMod q) (ZMod q) :=
  fun α u => monomial α.1 u

/-- The column `(g(u))_{g ∈ M_{m,d,q}}` of `E_q(m, d)` at the point `u` (the columns of `U^d`,
p. 28). -/
def column (m q : ℕ) (d : ℤ) (u : Fin m → ZMod q) : Monos m q d → ZMod q :=
  fun α => EMat m q d α u

/-- The equivalence `e ∼_d e′` of error patterns `e, e′ ∈ F_q^{q^m}` (Definition 5.10, p. 28):
`∑_x e(x) f(x) = ∑_x e′(x) f(x)` for every `f ∈ P_{m,d,q}`. -/
def simD (m q : ℕ) [NeZero q] (d : ℤ) (e e' : (Fin m → ZMod q) → ZMod q) : Prop :=
  ∀ f ∈ polySpace m q d, ∑ x, e x * f x = ∑ x, e' x * f x

/-- The Hamming weight `wt(e) = |{x : e(x) ≠ 0}|` of an error pattern. -/
def wt {m q : ℕ} [NeZero q] (e : (Fin m → ZMod q) → ZMod q) : ℕ :=
  (Finset.univ.filter fun x => e x ≠ 0).card

end NoLowDegTest


