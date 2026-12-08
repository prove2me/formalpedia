-- Prove2me | Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC
-- name    : EisertEntQIT_Transformations_LOCC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:07:39.9602+00:00
-- url     : https://prove2.me/theorems/ca48ec3e-f944-5423-9f44-af4e1ccee2c0
-- title:
--   σ → ρ under LOCC and ELOCC, catalyst tensor σ ⊗ ω, separable operations, fidelity ⟨φ|ρ|φ⟩, F_LOCC and F_ELOCC
-- statement:
--   * **$\sigma\to\rho$ under LOCC** (`LOCCReach`, Eq. (3.1), p. 56): some trace-preserving LOCC operation $\mathcal E$ on $\mathcal H$ (the published `WildeQIT.EntManip.IsLOCC`: finite compositions of one-way rounds in either direction with arbitrary finite-dimensional intermediate local systems) has $\mathcal E(\sigma)=\rho$.
--   * **$X\otimes W$ on $(\mathcal H_A\otimes\mathcal K_A)\otimes(\mathcal H_B\otimes\mathcal K_B)$** (`catTensor`, and `catVec` for vectors): the tensor product with a second bipartite system, regrouped so that Alice holds $\mathcal H_A\otimes\mathcal K_A$ (p. 62).
--   * **$\sigma\to\rho$ under ELOCC** (`ELOCCReach`, Eqs. (3.32)-(3.33), p. 62): there are finite-dimensional $\mathcal K=\mathcal K_A\otimes\mathcal K_B$ and a unit vector $w\in\mathcal K$ with $\sigma\otimes|w\rangle\langle w|\to\rho\otimes|w\rangle\langle w|$ under LOCC.
--   * **Separable operation** (`sepMap`, Eq. (1.22)): $X\mapsto\sum_{k=1}^K(A_k\otimes B_k)X(A_k\otimes B_k)^\dagger$, no normalization built in.
--   * **Fidelity with a pure state** (`fidPure`, Eqs. (3.30), (3.64)): $\langle\varphi|\rho|\varphi\rangle$ (real part).
--   * **$F_{\rm LOCC}(\sigma,|\varphi\rangle\langle\varphi|)$** (Eq. (3.31)) and **$F_{\rm ELOCC}(\sigma,|\varphi\rangle\langle\varphi|)$** (Eq. (3.65)): the maximum of $\langle\varphi|\rho|\varphi\rangle$ over states $\rho$ with $\sigma\to\rho$ under LOCC, resp. ELOCC.
--
--   **Formalization Note** The maxima are `sSup`s of the attainable values: for a state $\sigma$ and a unit $\varphi$ the sets are nonempty ($\sigma\to\sigma$) and bounded by $1$, so no junk value enters; the book asserts attainment (pp. 61, 69), and then `sSup` is the maximum. Types are in `Type`, as the published `IsLOCC` requires.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, pp. 13-14, 56, 61-62, 67-68 (PDF 23-24, 66, 71-72, 77-78), Eqs. (1.22), (3.1), (3.30)-(3.33), (3.64)-(3.66)

import Mathlib
import Definitions.hex_f6.hex_c4.Def_EisertEntQIT_Transformations_Basic
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC

/-!
# `σ → ρ` under LOCC and under ELOCC, the fidelity with a pure state, `F_LOCC` and `F_ELOCC`

J. Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, pp. 13-14
(PDF 23-24: LOCC operations), p. 56 (PDF 66: Eq. (3.1)), p. 61 (PDF 71: Eqs. (3.30)-(3.31)),
p. 62 (PDF 72: Eqs. (3.32)-(3.33)), pp. 67-68 (PDF 77-78: Eqs. (3.64)-(3.66)).

LOCC operations are the published `WildeQIT.EntManip.IsLOCC`: finite compositions of one-way
rounds in either direction (a local instrument of one party, its outcome communicated, a channel
of the other party conditioned on it), with arbitrary finite-dimensional intermediate local
systems. These are the trace-preserving operations built from "any number of rounds of performing
measurements and communicating the results from one party to the other" (p. 14).
-/

namespace EisertEntQIT.Transformations

open scoped ComplexConjugate ComplexOrder Matrix

/-- **`σ → ρ` under LOCC**, Eq. (3.1), p. 56 (PDF 66): there is a trace-preserving LOCC operation
`E` on `H = H_A ⊗ H_B` with `E(σ) = ρ`. -/
def LOCCReach {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ E : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ,
    WildeQIT.EntManip.IsLOCC E ∧ E σ = ρ

/-- The operator `X ⊗ W` on `H ⊗ K`, written on `(H_A ⊗ K_A) ⊗ (H_B ⊗ K_B)` (p. 62: "local
operations of Alice … are operations in `H_A ⊗ K_A`"): its entry at `((i, k), (j, l))`,
`((i', k'), (j', l'))` is `X_{(i, j), (i', j')} W_{(k, l), (k', l')}`. -/
def catTensor {a b ka kb : Type} (X : Matrix (a × b) (a × b) ℂ)
    (W : Matrix (ka × kb) (ka × kb) ℂ) :
    Matrix ((a × ka) × (b × kb)) ((a × ka) × (b × kb)) ℂ :=
  Matrix.of fun p q => X (p.1.1, p.2.1) (q.1.1, q.2.1) * W (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- The vector `|v⟩ ⊗ |w⟩ ∈ H ⊗ K`, written on `(H_A ⊗ K_A) ⊗ (H_B ⊗ K_B)` (the vector form of
`catTensor`: `catTensor |v⟩⟨v| |w⟩⟨w| = |v ⊗ w⟩⟨v ⊗ w|`). -/
noncomputable def catVec {a b ka kb : Type} (v : EuclideanSpace ℂ (a × b))
    (w : EuclideanSpace ℂ (ka × kb)) : EuclideanSpace ℂ ((a × ka) × (b × kb)) :=
  WithLp.toLp 2 fun p => v (p.1.1, p.2.1) * w (p.1.2, p.2.2)

/-- **`σ → ρ` under ELOCC**, Eqs. (3.32)-(3.33), p. 62 (PDF 72): there are another bipartite
system `K = K_A ⊗ K_B` (finite dimensional, arbitrary local dimensions) and a pure state
`ω = |w⟩⟨w|`, `‖w‖ = 1`, of `K` such that `σ ⊗ ω → ρ ⊗ ω` under LOCC, Alice acting on
`H_A ⊗ K_A` and Bob on `H_B ⊗ K_B`. -/
def ELOCCReach {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ (ka kb : Type) (_ : Fintype ka) (_ : DecidableEq ka) (_ : Fintype kb) (_ : DecidableEq kb)
    (w : EuclideanSpace ℂ (ka × kb)), ‖w‖ = 1 ∧
      LOCCReach (catTensor σ (QAlgorithms.pureDensity w)) (catTensor ρ (QAlgorithms.pureDensity w))

/-- **Fidelity with a pure state** `F(ρ, |φ⟩⟨φ|) = ⟨φ|ρ|φ⟩`, Eqs. (3.30), (3.64), pp. 61, 67
(real part; real for Hermitian `ρ`). -/
noncomputable def fidPure {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) : ℝ :=
  (∑ i, ∑ j, conj (φ i) * ρ i j * φ j).re

/-- **`F_LOCC(σ, |φ⟩⟨φ|) = max_{ρ ∈ S^σ_LOCC(H)} ⟨φ|ρ|φ⟩`**, Eq. (3.31), p. 61 (PDF 71), where
`S^σ_LOCC(H)` is the set of states `ρ` with `σ → ρ` under LOCC.

**Formalization Note** The maximum is the supremum `sSup` of the attainable values. For a state
`σ` and a unit vector `φ` the set is nonempty (`σ → σ`) and bounded above by `1`, so no junk value
enters; the book asserts that the maximum is attained (p. 61), in which case `sSup` is that
maximum. -/
noncomputable def FLOCC {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : Matrix (a × b) (a × b) ℂ) (φ : EuclideanSpace ℂ (a × b)) : ℝ :=
  sSup {x : ℝ | ∃ ρ, QAlgorithms.IsDensityMatrix ρ ∧ LOCCReach σ ρ ∧ x = fidPure ρ φ}

/-- **`F_ELOCC(σ, |φ⟩⟨φ|) = max_{ρ ∈ S^σ_ELOCC(H)} ⟨φ|ρ|φ⟩`**, Eq. (3.65), pp. 67-68
(PDF 77-78), where `S^σ_ELOCC(H)` is the set of states `ρ` with `σ → ρ` under ELOCC.

**Formalization Note** As for `FLOCC`: `sSup` of a nonempty set bounded above by `1` (for a state
`σ` and a unit `φ`); the book asserts compactness of `S^σ_ELOCC(H)` (p. 69). -/
noncomputable def FELOCC {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : Matrix (a × b) (a × b) ℂ) (φ : EuclideanSpace ℂ (a × b)) : ℝ :=
  sSup {x : ℝ | ∃ ρ, QAlgorithms.IsDensityMatrix ρ ∧ ELOCCReach σ ρ ∧ x = fidPure ρ φ}

/-- The **separable operation** `X ↦ Σ_{k=1}^K (A_k ⊗ B_k) X (A_k ⊗ B_k)†` with Kraus operators
`A_k ⊗ B_k`, `A_k` acting on Alice's space `α` and `B_k` on Bob's space `β`, Eq. (1.22), p. 14
(PDF 24), and Eq. (3.78), p. 71 (PDF 81, numerator). No normalization is imposed here; the
statements that use it state the one they need. -/
def sepMap {α β : Type} [Fintype α] [Fintype β] {K : ℕ} (A : Fin K → Matrix α α ℂ)
    (B : Fin K → Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  ∑ k, Matrix.kronecker (A k) (B k) * X * (Matrix.kronecker (A k) (B k))ᴴ

end EisertEntQIT.Transformations


