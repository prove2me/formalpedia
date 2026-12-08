-- Prove2me | Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
-- name    : FermiTrotter_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:31:11.970333+00:00
-- url     : https://prove2.me/theorems/9187450c-5965-518d-b877-f4de142d8fc1
-- title:
--   Fock space, $A_j$, $N_j$, the η-electron manifold, $\Pi_\eta$, number preservation, the seminorm $\|X\|_\eta$, norms, $H=T+V$, sparsity, nested commutators
-- statement:
--   The Fock space of $n$ spin orbitals (modes $0,\dots,n-1$) is $\mathbb C^{2^n}$ with orthonormal basis $|c\rangle=|c_0,\dots,c_{n-1}\rangle$, $c_j\in\{0,1\}$; vectors carry the Euclidean inner product.
--
--   * $A_j$ is the Jordan–Wigner annihilation operator $A_j|\dots1_j\dots\rangle=(-1)^{\sum_{k<j}c_k}|\dots0_j\dots\rangle$, $A_j|\dots0_j\dots\rangle=0$ (Eq. (29); published `RealTsirelson.annihilation`), $A_j^\dagger$ its adjoint (Eq. (28)), $N_j=A_j^\dagger A_j$ and $N=\sum_jN_j$.
--   * The **η-electron subspace** is $\mathrm{span}\{|c\rangle:|c|=\eta\}$, $|c|=\sum_jc_j$; its unit vectors form the η-electron manifold; $\Pi_\eta$ is the orthogonal projection onto it.
--   * $X$ is **number-preserving** if every η-electron subspace is invariant under $X$.
--   * The **fermionic η-seminorm** is $\|X\|_\eta=\max_{|\psi_\eta\rangle,|\varphi_\eta\rangle}|\langle\varphi_\eta|X|\psi_\eta\rangle|$ (Eq. (33)); also $\max_{|\psi_\eta\rangle}|\langle\psi_\eta|X|\psi_\eta\rangle|$ and $\max_{|\psi_\eta\rangle}\mathrm{Re}\langle\psi_\eta|X|\psi_\eta\rangle$.
--   * $\|M\|$ is the spectral norm, $\|M\|_{\max}=\max_{i,j}|M_{ij}|$.
--   * $T=\sum_{j,k}\tau_{jk}A_j^\dagger A_k$, $V=\sum_{l,m}\nu_{lm}N_lN_m$ (Eq. (1)); the interactions are **$d$-sparse** if every row and column of $\tau$ and of $\nu$ has at most $d$ nonzero entries.
--   * $[X,Y]=XY-YX$; $\mathrm{ad}_X^pY=[X,\dots[X,Y]]$ ($p$ copies of $X$); $[X_{p+1},\cdots[X_2,X_1]]$ for a sequence; with $H_0=V$, $H_1=T$ and $\gamma\in\{0,1\}^{p+1}$ the nested commutator $[H_{\gamma_{p+1}},\cdots[H_{\gamma_2},H_{\gamma_1}]]$; $|\gamma|=\sum_q\gamma_q$.
--
--   **Formalization Note** The maxima are real suprema over the unit vectors of the η-electron subspace; they are bounded by $\|X\|$ and attained when $0\le\eta\le n$, the paper's range, which every statement assumes (for $\eta>n$ the subspace is $\{0\}$ and the value is $0$). Indices are 0-based, as in the paper. In Lean, `γ 0` is $\gamma_1$.
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, p. 4 (Eq. (1), d-sparse), p. 5 (Theorem 1: ‖·‖, ‖·‖_max), p. 11–12 (Eqs. (26)–(30), number-preserving operators, Π_η), p. 12 (Eq. (33)), p. 22 (H_0 = V, H_1 = T)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion

open scoped Matrix ComplexOrder InnerProductSpace

noncomputable section

namespace FermiTrotter

/-!
# Fock space, the η-electron manifold, the fermionic seminorm and the electronic Hamiltonian

Y. Su, H.-Y. Huang, E. T. Campbell, *Nearly tight Trotterization of interacting electrons*,
arXiv:2012.09194v2: Eq. (1) (p. 4), Theorem 1 (p. 5: `‖·‖`, `‖·‖_max`, d-sparse), Section 2.2
(p. 11–12: Eqs. (26)–(30), number-preserving operators, `Π_η`), Section 2.3 (p. 12: Eq. (33)),
Section 3.3 (p. 22: `H_0 = V`, `H_1 = T`, nested commutators) and Eq. (104) (p. 27–28).

* `n` spin orbitals (modes `0, …, n−1`); the Fock space `ℂ^{2^n}` has the orthonormal basis
  `|c⟩ = |c_0, …, c_{n−1}⟩`, `c : Fin n → Fin 2` (published `RealTsirelson.Fock n`), and vectors
  are `EuclideanSpace ℂ (Fock n)`.
* `ann j = A_j` is the published Jordan–Wigner annihilation operator
  `RealTsirelson.annihilation n j`: `A_j |…1_j…⟩ = (−1)^{Σ_{k<j} c_k} |…0_j…⟩`,
  `A_j |…0_j…⟩ = 0` (Eq. (29)); `cre j = A_j†` is its adjoint (Eq. (28)); `num j = N_j = A_j† A_j`,
  `numTot = N = Σ_j N_j` (published `RealTsirelson.numberOp`).
* The η-electron subspace is `span{|c⟩ : |c| = η}` (Eq. (27)); its unit vectors are the
  η-electron manifold. `etaProj η = Π_η` is the orthogonal projection onto it.
* `seminorm η X = ‖X‖_η = max_{|ψ_η⟩,|φ_η⟩} |⟨φ_η|X|ψ_η⟩|` (Eq. (33)).
* `kinetic τ = T = Σ_{j,k} τ_{jk} A_j† A_k`, `interaction ν = V = Σ_{l,m} ν_{lm} N_l N_m` (Eq. (1)).

**Formalization Note.** The maxima over the η-electron manifold are real suprema `⨆` over the
subtype of unit vectors of the η-electron subspace. The values are bounded by `‖X‖`, so these
are true suprema (and maxima, the unit sphere being compact) whenever the subspace is nonzero,
i.e. `η ≤ n`; for `η > n` the index type is empty and the value is `0`. Every statement that uses
them assumes `η ≤ n`, the paper's range `0 ≤ η ≤ n` (p. 12). The seminorm is defined for every
operator; statements carry number preservation as a hypothesis where the paper does.
-/

open RealTsirelson

variable {n : ℕ}

/-- Operators on the Fock space of `n` spin orbitals: `2^n × 2^n` complex matrices indexed by
configurations `c : Fin n → Fin 2`. -/
abbrev Op (n : ℕ) : Type := Matrix (Fock n) (Fock n) ℂ

/-- Vectors of the Fock space `ℂ^{2^n}` with the Euclidean inner product. -/
abbrev Vec (n : ℕ) : Type := EuclideanSpace ℂ (Fock n)

/-- The action `X|ψ⟩` of an operator on a vector. -/
def act (X : Op n) (ψ : Vec n) : Vec n := Matrix.toEuclideanLin X ψ

/-- The spectral norm `‖M‖` (largest singular value, the `ℓ²` operator norm) of a square complex
matrix. -/
def opNorm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖

/-- The max-norm `‖M‖_max = max_{i,j} |M_{ij}|`, the largest matrix element in absolute value. -/
def maxNorm {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := ⨆ i, ⨆ j, ‖M i j‖

/-- The annihilation operator `A_j` (Eq. (29)), the published Jordan–Wigner matrix. -/
def ann (j : Fin n) : Op n := annihilation n j

/-- The creation operator `A_j† ` (Eq. (28)), the adjoint of `A_j`. -/
def cre (j : Fin n) : Op n := (ann j)ᴴ

/-- The occupation-number operator `N_j = A_j† A_j`. -/
def num (j : Fin n) : Op n := cre j * ann j

/-- The particle-number operator `N = Σ_j N_j` (published `RealTsirelson.numberOp`). -/
def numTot : Op n := numberOp n

/-- The Hamming weight `|c| = Σ_j c_j` of a configuration (its number of electrons). -/
def weight (c : Fock n) : ℕ := ∑ k, (c k).val

/-- The computational basis vector `|c⟩`. -/
def basisVec (c : Fock n) : Vec n := EuclideanSpace.single c 1

/-- The η-electron subspace `span{|c⟩ : |c| = η}` (Eq. (27)). -/
def etaSpace (n η : ℕ) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ (basisVec '' {c : Fock n | weight c = η})

/-- The η-electron manifold: unit vectors `|ψ_η⟩` of the η-electron subspace. -/
def etaStates (n η : ℕ) : Type := {ψ : Vec n // ψ ∈ etaSpace n η ∧ ‖ψ‖ = 1}

/-- The orthogonal projection `Π_η` onto the η-electron subspace (diagonal, `1` on the
configurations of weight `η`). -/
def etaProj (n η : ℕ) : Op n := Matrix.diagonal fun c => if weight c = η then 1 else 0

/-- `X` is number-preserving: every η-electron subspace is invariant under `X` (p. 12). -/
def IsNumberPreserving (X : Op n) : Prop :=
  ∀ η : ℕ, ∀ ψ ∈ etaSpace n η, act X ψ ∈ etaSpace n η

/-- The fermionic η-seminorm `‖X‖_η = max_{|ψ_η⟩,|φ_η⟩} |⟨φ_η|X|ψ_η⟩|` (Eq. (33)). -/
def seminorm (η : ℕ) (X : Op n) : ℝ :=
  ⨆ ψ : etaStates n η, ⨆ φ : etaStates n η, ‖⟪φ.1, act X ψ.1⟫_ℂ‖

/-- The maximum expectation `max_{|ψ_η⟩} |⟨ψ_η|X|ψ_η⟩|` (Proposition 6). -/
def expectMax (η : ℕ) (X : Op n) : ℝ := ⨆ ψ : etaStates n η, ‖⟪ψ.1, act X ψ.1⟫_ℂ‖

/-- The maximum of the real part of the expectation, `max_{|ψ_η⟩} Re⟨ψ_η|X|ψ_η⟩`; for a positive
semidefinite `X` it is `max_{|ψ_η⟩} ⟨ψ_η|X|ψ_η⟩` (Lemma 3, Eq. (54)). -/
def expectMaxRe (η : ℕ) (X : Op n) : ℝ := ⨆ ψ : etaStates n η, (⟪ψ.1, act X ψ.1⟫_ℂ).re

/-! ### The interacting-electronic Hamiltonian (1) -/

/-- The hopping term `T = Σ_{j,k} τ_{jk} A_j† A_k` of Eq. (1). -/
def kinetic (τ : Matrix (Fin n) (Fin n) ℂ) : Op n := ∑ j, ∑ k, τ j k • (cre j * ann k)

/-- The interaction term `V = Σ_{l,m} ν_{lm} N_l N_m` of Eq. (1). -/
def interaction (ν : Matrix (Fin n) (Fin n) ℂ) : Op n := ∑ l, ∑ m, ν l m • (num l * num m)

/-- The interactions are `d`-sparse (p. 4): every row and every column of `τ` and of `ν` has at
most `d` nonzero entries. -/
def IsSparse (d : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i : Fin n,
    (Finset.univ.filter fun j => τ i j ≠ 0).card ≤ d ∧
    (Finset.univ.filter fun j => τ j i ≠ 0).card ≤ d ∧
    (Finset.univ.filter fun j => ν i j ≠ 0).card ≤ d ∧
    (Finset.univ.filter fun j => ν j i ≠ 0).card ≤ d

/-! ### Commutators -/

/-- The commutator `[X, Y] = XY − YX`. -/
def comm {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ := X * Y - Y * X

/-- The `p`-fold nested commutator `[X, … [X, Y]]` with `p` copies of `X`
(`adIter X 0 Y = Y`). -/
def adIter {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (p : ℕ) (Y : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (comm X)^[p] Y

/-- The nested commutator `[X_{p+1}, ⋯ [X_2, X_1]]` of a sequence `X : Fin (p+1) → _`
(`X 0` is the paper's `X_1`, the innermost operator; `X (Fin.last p)` the outermost). -/
def nestedCommSeq {ι : Type} [Fintype ι] {p : ℕ} (X : Fin (p + 1) → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (List.ofFn fun i : Fin p => X i.succ).foldl (fun acc Y => comm Y acc) (X 0)

/-- `H_0 = V`, `H_1 = T` (p. 10, p. 22). -/
def hamTerm (τ ν : Matrix (Fin n) (Fin n) ℂ) (g : Fin 2) : Op n :=
  if g = 0 then interaction ν else kinetic τ

/-- The nested commutator `[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]`, `H_0 = V`, `H_1 = T`,
`γ ∈ {0,1}^{p+1}` (`γ 0` is the paper's `γ_1`). -/
def nestedComm (τ ν : Matrix (Fin n) (Fin n) ℂ) {p : ℕ} (γ : Fin (p + 1) → Fin 2) : Op n :=
  nestedCommSeq fun q => hamTerm τ ν (γ q)

/-- `|γ| = Σ_q γ_q`, the number of `T`'s in the nested commutator. -/
def gammaWeight {p : ℕ} (γ : Fin (p + 1) → Fin 2) : ℕ := ∑ q, (γ q).val

end FermiTrotter


