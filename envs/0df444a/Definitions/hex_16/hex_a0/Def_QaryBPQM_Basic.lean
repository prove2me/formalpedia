-- Prove2me | Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
-- name    : QaryBPQM_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:14.258486+00:00
-- url     : https://prove2.me/theorems/16a092d7-43f7-5267-b206-727447b89c1c
-- title:
--   Symmetric $q$-ary pure-state channels: Fourier vectors, Gram matrix, eigen list, canonical states
-- statement:
--   This module fixes the objects of Section II of the paper. The input alphabet is $[q]=\mathbb Z_q$ and all index arithmetic is modulo $q$.
--
--   1. $\omega=e^{2\pi i/q}$, and $\omega^k$ for $k\in\mathbb Z_q$ is well defined because $\omega^q=1$.
--   2. The **Fourier vectors** $|v_m\rangle\in\mathbb C^q$ have components $\langle j|v_m\rangle=\omega^{jm}/\sqrt q$.
--   3. A $q\times q$ matrix $G$ indexed by $\mathbb Z_q$ is **circulant** when $G_{i,j}=g_{j-i}$, where $g=G_{0,:}$ is its first row.
--   4. The **Gram matrix** of states $\{|\psi_u\rangle\}_{u\in[q]}$ is $G_{i,j}=\langle\psi_i|\psi_j\rangle$.
--   5. The **eigen list** of $G$ is $\lambda_m=\sum_{j\in[q]}g_j\,\omega^{jm}$, ordered by the Fourier vector $|v_m\rangle$ on which (for circulant $G$) it is the eigenvalue. A real list $\lambda$ *is the eigen list* of a family of states when these equalities hold. A list is **admissible** when $\lambda_j\ge0$ and $\sum_j\lambda_j=q$.
--   6. A **symmetric $q$-ary pure-state channel (PSC)** $W:u\mapsto|\psi_u\rangle\langle\psi_u|$ is given by unit vectors $\psi_u$ in a finite-dimensional complex inner-product space whose Gram matrix is circulant.
--   7. The **canonical states** of a list $\lambda$ (Eq. (1)) are
--   $$|\psi_u\rangle=\frac1{\sqrt q}\sum_{j\in[q]}\sqrt{\lambda_j}\,\omega^{-uj}\,|v_j\rangle .$$
--   8. Two PSCs $u\mapsto|\psi_u\rangle\langle\psi_u|$ and $u\mapsto|\psi'_u\rangle\langle\psi'_u|$ are **isometrically equivalent** (Definition 2) when a linear isometry $V$ defined on the span of the $\psi_u$ satisfies $V|\psi_u\rangle=|\psi'_u\rangle$ for every $u$.
--   9. The **normalized eigen list** is $\mu_j=\lambda_j/q$, the **Shannon entropy** is $H(\mu)=-\sum_j\mu_j\log\mu_j$ (natural logarithm, $0\log0=0$), and the **cyclic convolution** is $(\mu^{(1)}*\mu^{(2)})_j=\sum_k\mu^{(1)}_k\mu^{(2)}_{j-k}$. A probability vector has nonnegative entries summing to one.
--
--   These are the objects in which all eigen-list update rules and information measures of the mission are written.
--
--   **Formalization Note** $\mathbb Z_q$ is `ZMod q` and $\omega^k$ is computed from the representative `k.val`. States live in `EuclideanSpace ℂ ι` for an arbitrary finite type `ι`, so the output dimension is not fixed to $q$. The inner product is conjugate-linear in its first argument, matching $\langle\psi_i|\psi_j\rangle$. The isometry of Definition 2 is taken on the span of the outputs because the two output spaces may have different dimensions.
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Definitions 2–4, Section II-C, Eq. (1) and Lemma 5 (PDF p. 2); Lemma 23 (PDF p. 18)

import Mathlib

/-!
# Symmetric q-ary pure-state channels: roots of unity, Fourier vectors, Gram matrices, eigen lists

Mandal, Pfister, *Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State
Channels*, arXiv:2601.21330v1, Section II-B/C (PDF pp. 1–2), Appendix B (PDF p. 7),
Appendix G (PDF p. 18).

The input alphabet is `[q] = ℤ_q`, encoded as `ZMod q`; all index arithmetic is modulo `q`.
Output states live in `EuclideanSpace ℂ ι` for an arbitrary finite index type `ι`.
-/

noncomputable section

namespace QaryBPQM

open Finset
open scoped ComplexConjugate InnerProductSpace

/-- `ω^k` for `k ∈ ℤ_q`, where `ω = e^{2πi/q}` is the primitive `q`-th root of unity
(arXiv:2601.21330v1, Section II-C, PDF p. 2). Since `ω^q = 1`, `ω^k` depends only on the residue of
`k` modulo `q`; it is computed from the representative `k.val ∈ {0, …, q−1}`. -/
def rou (q : ℕ) (k : ZMod q) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k.val : ℕ) : ℂ) / (q : ℂ))

/-- The `m`-th Fourier vector as a function, `⟨j|v_m⟩ = ω^{jm}/√q`
(arXiv:2601.21330v1, Section II-C, PDF p. 2). -/
def fourierFn (q : ℕ) (m : ZMod q) : ZMod q → ℂ :=
  fun j => rou q (j * m) / ((Real.sqrt q : ℝ) : ℂ)

/-- The `m`-th Fourier vector `|v_m⟩ ∈ ℂ^q`, `⟨j|v_m⟩ = ω^{jm}/√q` (PDF p. 2). -/
def fourierVec (q : ℕ) (m : ZMod q) : EuclideanSpace ℂ (ZMod q) :=
  WithLp.toLp 2 (fourierFn q m)

/-- A `q × q` matrix indexed by `ℤ_q` is **circulant** when `G_{i,j} = g_{j−i}` with
`g = G_{0,:}` its first row (arXiv:2601.21330v1, Section II-C, PDF p. 2). -/
def IsCirculantMat {q : ℕ} (G : Matrix (ZMod q) (ZMod q) ℂ) : Prop :=
  ∀ i j : ZMod q, G i j = G 0 (j - i)

/-- The **Gram matrix** `G_{i,j} = ⟨ψ_i|ψ_j⟩` of a family of vectors indexed by `ℤ_q`
(the inner product is conjugate-linear in the first argument) (PDF p. 2). -/
def gram {q : ℕ} {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  fun i j => ⟪ψ i, ψ j⟫_ℂ

/-- The (complex) **eigen list** of a matrix in the Fourier ordering of Lemma 5:
`λ_m = Σ_{j ∈ [q]} g_j ω^{jm}` with `g = G_{0,:}` the first row (PDF p. 2). For a circulant
matrix `λ_m` is the eigenvalue of `G` on the Fourier vector `|v_m⟩` (Lemma 5). -/
def eigenList {q : ℕ} [NeZero q] (G : Matrix (ZMod q) (ZMod q) ℂ) (m : ZMod q) : ℂ :=
  ∑ j : ZMod q, G 0 j * rou q (j * m)

/-- `λ : ℤ_q → ℝ` is **the eigen list** of the family `ψ`: for every `m`, `λ_m` equals the eigen
list entry `Σ_j g_j ω^{jm}` of the Gram matrix of `ψ` (Lemma 5, PDF p. 2). The eigen list of a
Gram matrix is always real, so every family has exactly one real eigen list. -/
def HasEigenList {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (lam : ZMod q → ℝ) : Prop :=
  ∀ m : ZMod q, ((lam m : ℝ) : ℂ) = eigenList (gram ψ) m

/-- A **symmetric q-ary pure-state channel** `W : u ↦ |ψ_u⟩⟨ψ_u|`, given by its output states:
every `ψ_u` is a pure state (a unit vector) and the Gram matrix of `{ψ_u}_{u ∈ [q]}` is circulant
(Definitions 3–4, PDF p. 2). -/
def IsSymPSC {q : ℕ} {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι) : Prop :=
  (∀ u : ZMod q, ‖ψ u‖ = 1) ∧ IsCirculantMat (gram ψ)

/-- The **canonical states** of Eq. (1) for a list `λ`:
`|ψ_u⟩ = (1/√q) Σ_{j ∈ [q]} √λ_j ω^{−uj} |v_j⟩` (arXiv:2601.21330v1, Eq. (1), PDF p. 2). -/
def canonState {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (u : ZMod q) : EuclideanSpace ℂ (ZMod q) :=
  ∑ j : ZMod q, (((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(u * j)) / ((Real.sqrt q : ℝ) : ℂ)) •
    fourierVec q j

/-- The rank-one density matrix `|ψ⟩⟨ψ|`, entries `ψ_a \overline{ψ_b}`. -/
def pureDM {ι : Type} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  fun a b => ψ a * conj (ψ b)

/-- The pure-state CQ channel `W : u ↦ |ψ_u⟩⟨ψ_u|` (Definition 3, PDF p. 2). -/
def pureChan {q : ℕ} {ι : Type} (ψ : ZMod q → EuclideanSpace ℂ ι) : ZMod q → Matrix ι ι ℂ :=
  fun u => pureDM (ψ u)

/-- **Isometric equivalence of pure-state channels** (Definition 2, PDF p. 2, read on the output
spans): `W : u ↦ |ψ_u⟩⟨ψ_u|` and `W' : u ↦ |ψ'_u⟩⟨ψ'_u|` are isometrically equivalent when there is
a linear isometry `V` from the span of the outputs `{ψ_u}` into the output space of `W'` with
`V|ψ_u⟩ = |ψ'_u⟩` for every `u`, so `W'(u) = V W(u) V†`. -/
def IsoEquivPSC {q : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι']
    (ψ : ZMod q → EuclideanSpace ℂ ι) (ψ' : ZMod q → EuclideanSpace ℂ ι') : Prop :=
  ∃ V : (Submodule.span ℂ (Set.range ψ)) →ₗᵢ[ℂ] EuclideanSpace ℂ ι',
    ∀ u : ZMod q, V ⟨ψ u, Submodule.subset_span ⟨u, rfl⟩⟩ = ψ' u

/-- The **normalized eigen list** `μ_j = λ_j / q` (PDF p. 2, after Lemma 6). -/
def normEigen {q : ℕ} (lam : ZMod q → ℝ) : ZMod q → ℝ :=
  fun j => lam j / q

/-- The **Shannon entropy** `H(μ) = −Σ_j μ_j log μ_j` (natural logarithm, `0 log 0 = 0`) (PDF p. 2). -/
def shannon {q : ℕ} [NeZero q] (μ : ZMod q → ℝ) : ℝ :=
  ∑ j : ZMod q, Real.negMulLog (μ j)

/-- The **cyclic convolution** on `ℤ_q`: `(μ₁ ∗ μ₂)_j = Σ_k μ₁_k μ₂_{j−k}` (PDF p. 18, Lemma 23). -/
def cconv {q : ℕ} [NeZero q] (μ₁ μ₂ : ZMod q → ℝ) : ZMod q → ℝ :=
  fun j => ∑ k : ZMod q, μ₁ k * μ₂ (j - k)

/-- `μ` is a **probability vector** on a finite alphabet: nonnegative entries summing to one. -/
def IsProbVec {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- `λ` is an admissible **eigen list** of a symmetric q-ary PSC: nonnegative entries summing to
`q` (PDF p. 2: eigenvalues of a Gram matrix are nonnegative, and they sum to `q` by Lemma 6). -/
def IsEigenListVec {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ ∑ j : ZMod q, lam j = q

end QaryBPQM


