-- Prove2me | Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
-- name    : Sawin2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T15:56:58.999999+00:00
-- url     : https://prove2.me/theorems/eddb0483-8374-5c2e-963a-0156b3d0588e
-- title:
--   Sawin's reformulation of Theorem C over $\mathbb Q$: Gram determinants, saturated bases, index certificates
-- statement:
--   These definitions set up the linear algebra behind Will Sawin's reformulation of Theorem C in Kyle Pratt's note *GRH from A, B, C*, in the simplest setting: the base field $\mathbb Q$ with its one real embedding and the standard dot product on $\mathbb Q^d$.
--
--   1. **Gram determinant.** For an $n\times d$ rational matrix $M$ with rows $m_1,\dots,m_n$,
--   $$G(M)=\det\bigl(MM^{\mathsf T}\bigr)=\det\bigl(\langle m_i,m_j\rangle\bigr)_{1\le i,j\le n},$$
--   computed in $\mathbb R$. It is the squared covolume of the rows; Pratt writes it $\operatorname{covol}^2_\sigma(y)$.
--   2. **Integral vector.** A vector $v\in\mathbb Q^d$ is integral when every coordinate lies in $\mathbb Z$.
--   3. **Saturated basis.** An integer matrix $B\in\mathbb Z^{n\times d}$ is a saturated basis when its rows are linearly independent over $\mathbb Q$ and every rational combination $cB$ ($c\in\mathbb Q^n$) that is integral has integral coefficients $c$. Equivalently, the rows of $B$ form a $\mathbb Z$-basis of the saturated lattice $\mathbb Z^d\cap\operatorname{span}_{\mathbb Q}(\text{rows of }B)$.
--   4. **Admissible certificate.** For a family $y\in\mathbb Q^{n\times d}$, an integer matrix $u\in\mathbb Z^{n\times n}$ is admissible when $\det u\neq0$ and every row of $uy$ is integral. Its cost $\log|\det u|$ is a global logarithmic index.
--   5. **$\ell$-integral rational.** A rational $q$ is $\ell$-integral when $\ell$ does not divide its reduced denominator.
--   6. **Local certificate.** For costs $e:\mathbb N\to\mathbb R$ and a budget $\delta\in\mathbb R$, the family $y$ has a local certificate when
--      - $\sum_{\ell\in U}e(\ell)\le\delta$ for every finite set $U\subset\mathbb N$, and
--      - for every prime $\ell$ there is a rational matrix $u_\ell\in\mathbb Q^{n\times n}$ with $e^{-e(\ell)}\le|\det u_\ell|_\ell$ (the $\ell$-adic absolute value) such that every entry of $u_\ell y$ is $\ell$-integral.
--
--      This mirrors the prime-by-prime logarithmic index `GRHLean.Data.IndexLe` of the Lean proof of GRH.
--   7. **Global cost.** For $u\in\mathbb Z^{n\times n}$ and a natural number $\ell$, the cost $v_\ell(|\det u|)\log\ell$, where $v_\ell$ is the exponent of $\ell$ in the factorization (zero when $\ell$ is not prime).
--
--   These definitions are used to state that Theorem C's inequality $V+2I\ge X$, quantified over all families, is equivalent to a lower bound on the covolumes of saturated sublattices.
--
--   **Formalization Note** The Gram determinant is computed after casting to $\mathbb R$ so that logarithms can be taken. The local certificate does not require $u_\ell$ itself to be $\ell$-integral (the GRHLean definition does); dropping that condition only weakens the hypothesis.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 3 (squared covolume, logarithmic index) and Section 4, Theorem 4.1, statement C; W. Sawin, replies to that note (Dec 2026) identifying the logarithmic index with a lattice index; GRHLean.Data.IndexLe (lsernau/grh-lean @72fead1, grh-compact).

import Mathlib

/-!
# Definitions for Sawin's reformulation of Theorem C over ℚ

Sources: K. Pratt, "GRH from A, B, C" (note, December 2026),
https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1 (C);
W. Sawin, replies to that note (December 2026): the logarithmic index is a lattice index, so C is a
covolume lower bound for saturated sublattices. These definitions treat the base field ℚ with its
one real embedding and the standard dot product.
-/

namespace Sawin2026

open Matrix

/-- Gram determinant `det (M Mᵀ)` of the rows of a rational matrix, computed in `ℝ`. -/
noncomputable def gram {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) : ℝ :=
  ((M.map (Rat.cast : ℚ → ℝ)) * (M.map (Rat.cast : ℚ → ℝ))ᵀ).det

/-- A rational vector with integer entries. -/
def IsIntVec {d : ℕ} (v : Fin d → ℚ) : Prop := ∀ j, ∃ z : ℤ, v j = z

/-- The rows of `B` form a `ℤ`-basis of the saturated lattice `ℤ^d ∩ span_ℚ (rows of B)`:
they are `ℚ`-independent, and a rational combination of them that is an integer vector has
integer coefficients. -/
def IsSaturatedBasis {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) : Prop :=
  LinearIndependent ℚ (fun i => B.map (Int.cast : ℤ → ℚ) i) ∧
  ∀ c : Fin n → ℚ, IsIntVec (c ᵥ* B.map (Int.cast : ℤ → ℚ)) → IsIntVec c
/-- Admissible index certificate for a family `y`: an integer matrix with nonzero determinant
that makes every row of `u · y` integral. -/
def Admissible {n d : ℕ} (y : Matrix (Fin n) (Fin d) ℚ) (u : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  u.det ≠ 0 ∧ ∀ i, IsIntVec ((u.map (Int.cast : ℤ → ℚ) * y) i)

/-- A rational is `l`-integral when `l` does not divide its denominator. -/
def IsLocInt (l : ℕ) (q : ℚ) : Prop := ¬ l ∣ q.den

/-- A local certificate for `y` with total cost `δ`, in the shape of `GRHLean.Data.IndexLe`. -/
def LocalCert {n d : ℕ} (y : Matrix (Fin n) (Fin d) ℚ) (e : ℕ → ℝ) (δ : ℝ) : Prop :=
  (∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l, l.Prime → ∃ u : Matrix (Fin n) (Fin n) ℚ,
    Real.exp (-e l) ≤ (padicNorm l u.det : ℝ) ∧ ∀ i j, IsLocInt l ((u * y) i j)

/-- The cost at `l` of a global certificate `u`: `v_l(det u) · log l`. -/
noncomputable def globalCost {n : ℕ} (u : Matrix (Fin n) (Fin n) ℤ) (l : ℕ) : ℝ :=
  (u.det.natAbs.factorization l : ℝ) * Real.log l

end Sawin2026


