-- Prove2me | Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic
-- name    : OneShotDecoupling_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:51.560556+00:00
-- url     : https://prove2.me/theorems/35e80d80-cedc-57af-b8dd-0d8a5eb8c458
-- title:
--   CPMs, TPCPMs, the Choi–Jamiołkowski operator $J(\mathcal T)$, the swap operator, root fidelity
-- statement:
--   Systems are finite types $A$, with $\mathcal H_A=\mathbb C^A$; operators on $\mathcal H_A\otimes\mathcal H_B$ are matrices indexed by $A\times B$. Maps $\mathcal L(\mathcal H_A)\to\mathcal L(\mathcal H_B)$ are $\mathbb C$-linear.
--
--   * $\mathcal T_{A\to B}(\rho_{AE})$ means $(\mathcal T\otimes\mathrm{id}_E)(\rho_{AE})$ (`applyFirst`), and `applySecond` is $\mathrm{id}\otimes\mathcal T$; both use the published tensor product of maps `QFairEx.kronMap`.
--   * A **CPM** (p. 5) is a map with $\mathcal T\otimes\mathrm{id}_n$ positive for every $n$; a **TPCPM** is also trace preserving.
--   * $|\Phi\rangle\langle\Phi|_{AA'}$ with the **normalized** $|\Phi\rangle=|A|^{-1/2}\sum_i|i\rangle|i\rangle$ (footnote 3), and the **Choi–Jamiołkowski operator** $J(\mathcal T)=(\mathcal I_A\otimes\mathcal T_{A'\to B})(|\Phi\rangle\langle\Phi|_{AA'})$ (4).
--   * The **swap** $F(|i\rangle\otimes|j\rangle)=|j\rangle\otimes|i\rangle$ (Lemma 3.4).
--   * $M^t$ for positive semidefinite $M$ by the functional calculus (`rpowM`); $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ as $\ker\sigma\subseteq\ker\rho$; the root **fidelity** $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ with the trace norm without $1/2$ (p. 5, footnote 2); $|\psi\rangle\langle\psi|$; and $U_A\rho_{AE}U_A^\dagger$ (`conjFirst`).
--
--   **Formalization Note.** `rpowM` uses `Real.rpow` with $0^t=0$, so for negative $t$ it is the inverse power on the support; every theorem that uses a negative power states the invertibility or support condition it needs. Reduced operators are `QFairEx.ptraceLeft`/`ptraceRight`; the trace norm is the published `WildeQIT.traceNorm`.
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Section 2.1, Lemma 2.1 and Eq. (4), pp. 5–6; Lemma 3.4, p. 10

import Mathlib
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace OneShotDecoupling

/-!
# Operators, completely positive maps, the Choi–Jamiołkowski operator, the swap operator

Dupuis, Berta, Wullschleger, Renner, *One-Shot Decoupling*, arXiv:1012.6044v3, Section 2.1,
pp. 5–6 (Lemma 2.1, Eq. (4), footnotes 2–3) and Lemma 3.4, p. 10.

* A system `A` is a finite type; `H_A = ℂ^A`, operators are `Matrix A A ℂ`, a bipartite operator
  on `H_A ⊗ H_B` is a `Matrix (A × B) (A × B) ℂ` (Kronecker convention, `A` first).
* Maps `L(H_A) → L(H_B)` are `ℂ`-linear maps `Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ`.
  `T_{A→B}(ρ_AE)` means `(T ⊗ id_E)(ρ_AE)`, written with the published tensor product of maps
  `QFairEx.kronMap`.
* Reduced operators `ρ_A = Tr_E ρ_AE` and `ρ_E = Tr_A ρ_AE` are the published partial traces
  `QFairEx.ptraceRight` and `QFairEx.ptraceLeft`.
-/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `(T ⊗ id_E)(X)`: the map `T` applied to the first factor of an operator on `H_A ⊗ H_E`
(p. 5: "for `M_A ∈ L(H_A)` we write `M_A = M_A ⊗ 𝟙_B`", and likewise for maps). -/
noncomputable def applyFirst {E : Type} [Fintype E] [DecidableEq E]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (A × E) (A × E) ℂ) :
    Matrix (B × E) (B × E) ℂ :=
  QFairEx.kronMap (⇑T) id X

/-- `(id_E ⊗ T)(X)`: the map `T` applied to the second factor of an operator on `H_E ⊗ H_A`. -/
noncomputable def applySecond {E : Type} [Fintype E] [DecidableEq E]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (E × A) (E × A) ℂ) :
    Matrix (E × B) (E × B) ℂ :=
  QFairEx.kronMap id (⇑T) X

/-- **CPM** (p. 5): `T : L(H_A) → L(H_B)` is completely positive, i.e. `T ⊗ id_n` maps positive
semidefinite operators on `H_A ⊗ ℂ^n` to positive semidefinite operators, for every `n`. -/
def IsCPM (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ), X.PosSemidef → (applyFirst T X).PosSemidef

/-- **TPCPM** (p. 5): a completely positive, trace-preserving map. -/
def IsTPCPM (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCPM T ∧ ∀ X : Matrix A A ℂ, (T X).trace = X.trace

/-- The projector `|Φ⟩⟨Φ|_{AA'}` onto the **normalized** maximally entangled vector
`|Φ⟩_{AA'} = |A|^{-1/2} Σ_i |i⟩_A ⊗ |i⟩_{A'}` with `H_{A'} ≅ H_A` (p. 6, below (4); footnote 3:
no extra factor `|A|`). -/
noncomputable def maxEntProj (A : Type) [Fintype A] [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card A : ℂ))⁻¹ else 0

/-- **Choi–Jamiołkowski operator** (Lemma 2.1, Eq. (4), p. 5):
`J(T_{A→B}) = (I_A ⊗ T_{A'→B})(|Φ⟩⟨Φ|_{AA'})`, an operator on `H_A ⊗ H_B`. With the normalized
`|Φ⟩`, `Tr J(T) = Tr T(𝟙_A/|A|)` and `τ_B = Tr_A J(T) = T(𝟙_A/|A|)`. -/
noncomputable def choi (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  applySecond T (maxEntProj A)

/-- The **swap operator** `F` on `H_A ⊗ H_{A'}` (Lemma 3.4, p. 10):
`F(|i⟩ ⊗ |j⟩) = |j⟩ ⊗ |i⟩`, i.e. `F_{(k,l),(i,j)} = δ_{kj} δ_{li}`. -/
def swapOp (A : Type) [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The power `M^t` of a positive semidefinite operator by the continuous functional calculus,
`x ↦ x^t` with Mathlib's `Real.rpow` (`0^t = 0` for `t ≠ 0`); for `t < 0` and invertible `M` this
is the inverse power, used for `σ^{-1/4}`, `σ^{-1/2}`, `σ^{1/2}`. -/
noncomputable def rpowM (M : Matrix A A ℂ) (t : ℝ) : Matrix A A ℂ :=
  cfc (fun x : ℝ => x ^ t) M

/-- `supp ρ ⊆ supp σ` for positive semidefinite `ρ, σ`, written as `ker σ ⊆ ker ρ`. -/
def SuppLE (ρ σ : Matrix A A ℂ) : Prop :=
  ∀ v : A → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The (root) **fidelity** `F(ρ, σ) = ‖√ρ √σ‖₁` (p. 5), with the trace norm
`‖M‖₁ = Tr √(M†M)` without a factor `1/2` (footnote 2; published `WildeQIT.traceNorm`). -/
noncomputable def fid (ρ σ : Matrix A A ℂ) : ℝ :=
  WildeQIT.traceNorm (CFC.sqrt ρ * CFC.sqrt σ)

/-- The rank-one operator `|ψ⟩⟨ψ|` of a vector `ψ`. -/
def proj (ψ : A → ℂ) : Matrix A A ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- `U_A ρ_AE U_A†`: a unitary on the first factor, `(U ⊗ 𝟙_E) ρ (U ⊗ 𝟙_E)†`. -/
def conjFirst {E : Type} [Fintype E] [DecidableEq E] (U : Matrix A A ℂ)
    (ρ : Matrix (A × E) (A × E) ℂ) : Matrix (A × E) (A × E) ℂ :=
  (U ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ

end OneShotDecoupling


