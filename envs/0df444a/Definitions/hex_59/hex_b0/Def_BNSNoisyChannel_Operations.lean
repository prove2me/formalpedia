-- Prove2me | Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
-- name    : BNSNoisyChannel_Operations
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:43.00284+00:00
-- url     : https://prove2.me/theorems/59b0ce03-50c9-5b49-a851-8d70e8d5cc24
-- title:
--   Quantum operations, von Neumann entropy, entropy exchange $S_e$, coherent information $I(\rho,\mathcal E)$, entanglement fidelity $F_e$, tensor products
-- statement:
--   A finite-dimensional Hilbert space is $\mathbb C^a$ for a finite type $a$; operators are $a\times a$ complex matrices, and an **operation** $\mathcal E$ from $\mathbb C^a$ to $\mathbb C^b$ is a map on operators.
--
--   * $\mathcal E$ is a **quantum operation** if it has an operator-sum form $\mathcal E(X)=\sum_i A_iXA_i^\dagger$ with $\sum_iA_i^\dagger A_i\le I$ (linear, completely positive, trace-non-increasing; (3.3), (3.15)). It is **trace-preserving** if moreover $\sum_iA_i^\dagger A_i=I$ (3.4). A **density operator** is positive semidefinite with trace one.
--   * The **von Neumann entropy** in bits is $S(\rho)=-\operatorname{tr}(\rho\log_2\rho)$, i.e. $\sum_\lambda-\lambda\log_2\lambda$ over the eigenvalues of the Hermitian operator $\rho$.
--   * A prime denotes normalization, $X'=X/\operatorname{tr}X$ (3.17). The **canonical purification** of $\rho$ is $|\psi\rangle=\sum_{r,q}(\sqrt\rho)_{qr}|r\rangle_R|q\rangle_Q$ with the reference $R$ a copy of $Q$; $\operatorname{tr}_R|\psi\rangle\langle\psi|=\rho$ (3.10). The operation $I_R\otimes\mathcal E$ acts blockwise on $RQ$ (3.11).
--   * The **entropy exchange** is $S_e(\rho,\mathcal E)=S(\rho^{R'Q'})$, the entropy of the normalized joint state $(I_R\otimes\mathcal E)(|\psi\rangle\langle\psi|)/\operatorname{tr}\mathcal E(\rho)$; by purity of $RQE$ it is the entropy of the initially pure environment (4.1), and it equals $S(W)$ with $W_{ij}=\operatorname{tr}(A_i\rho A_j^\dagger)/\operatorname{tr}\mathcal E(\rho)$ (4.2)–(4.3).
--   * The **coherent information** of a completely positive $\mathcal E$ (not necessarily trace-preserving) is
--   $$I(\rho,\mathcal E)=S\Big(\frac{\mathcal E(\rho)}{\operatorname{tr}\mathcal E(\rho)}\Big)-S_e(\rho,\mathcal E)\qquad(7.3).$$
--   * The **entanglement fidelity** of an operation $\mathcal E$ on $\mathbb C^a$ at an operator $X$ is the operator-sum expression (6.2),
--   $$F_e(X,\mathcal E)=\frac{\sum_i|\operatorname{tr}(A_iX)|^2}{\operatorname{tr}\mathcal E(X)}=\frac{\sum_{j,k,j',k'}X_{jk}\overline{X_{j'k'}}\,\mathcal E(|j\rangle\langle j'|)_{kk'}}{\operatorname{tr}\mathcal E(X)},$$
--   which for a density operator equals $\langle\psi|(I_R\otimes\mathcal E)(|\psi\rangle\langle\psi|)|\psi\rangle/\operatorname{tr}\mathcal E(\rho)$ (6.1). It is defined for every operator $X$, as the continuity lemma (6.14) uses it for $\rho+\Delta$.
--   * $\operatorname{tr}|\Delta|$ with $|\Delta|=\sqrt{\Delta^\dagger\Delta}$; tensor products $X\otimes Y$, $\otimes_i\rho_i$; the tensor product of operations $\mathcal E_1\otimes\mathcal E_2$ and $\otimes_i\mathcal E_i$ of a finite family, defined on the operator basis $(\otimes_i\mathcal E_i)(X)=\sum_{x,y}X_{xy}\otimes_i\mathcal E_i(|x_i\rangle\langle y_i|)$; the $n$-th power $\mathcal N^{\otimes n}$ on $(\mathbb C^a)^{\otimes n}\cong\mathbb C^{a^n}$; partial traces $\operatorname{tr}_1,\operatorname{tr}_2$.
--
--   **Formalization Note** Operations are plain maps `Matrix a a ℂ → Matrix b b ℂ` (`Op a b`); linearity and complete positivity come from the operator-sum form in `IsQuantumOperation`/`IsChannel` (finitely many Kraus operators, which always suffices in finite dimension). Entropy is `tr(cfc negMulLog ρ)/log 2` (continuous functional calculus; `0 log 0 = 0`). Normalization divides by the complex trace; every statement assumes the trace positive where the paper divides by it, or multiplies by it (a term with trace $0$ then contributes $0$, the paper's convention). The coherent information and the entropy exchange are defined through the canonical purification and so depend only on the map, not on a Kraus representation. No published definition is reused: the platform's coherent-information and entanglement-fidelity definitions assume trace-preserving channels and density inputs, while the paper needs both for trace-non-increasing operations and $F_e$ at non-positive operators.
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Sec. III, Eqs. (3.2)–(3.18), pp. 2–5; Sec. IV, Eqs. (4.1)–(4.3), p. 5; Sec. VI, Eqs. (6.1)–(6.2), p. 7; Sec. VII, Eq. (7.3), p. 9

import Mathlib

open Matrix
open scoped ComplexOrder

namespace BNSNoisyChannel

/-!
# Quantum operations, entropy, entropy exchange, coherent information, entanglement fidelity

Barnum, Nielsen, Schumacher, *Information transmission through a noisy quantum channel*,
arXiv:quant-ph/9702049v1, Sec. III (Eqs. (3.2)–(3.5), (3.10)–(3.18)), Sec. IV (Eqs. (4.1)–(4.3)),
Sec. VI (Eqs. (6.1)–(6.2)), Sec. VII (Eq. (7.3)), pp. 2–5, 7, 9.

Finite-dimensional Hilbert spaces are `ℂ^a` for finite types `a`; operators are `Matrix a a ℂ`.

* A **quantum operation** `E : Op a b` is a map with an operator-sum form
  `E(X) = Σᵢ Aᵢ X Aᵢ†` and `Σᵢ Aᵢ†Aᵢ ≤ I` (3.3), (3.15); it is **trace-preserving** when
  `Σᵢ Aᵢ†Aᵢ = I` (3.4).
* Entropies are von Neumann entropies in bits, `S(ρ) = −tr(ρ log₂ ρ)`.
* `(I_R ⊗ E)` acts blockwise on `Matrix (r × a) (r × a) ℂ` (reference first) (3.11).
* The canonical purification of `ρ` is `|ψ⟩ = Σ_{r,q} (√ρ)_{q r} |r⟩_R |q⟩_Q` on `R = Q` (3.10).
* A prime denotes normalization `X' = X / tr X` (3.17).
* **Entropy exchange** `S_e(ρ, E) = S(ρ_{R'Q'})`, the entropy of the normalized joint state
  `(I_R ⊗ E)(|ψ⟩⟨ψ|) / tr E(ρ)`; by purity of `RQE` this is the entropy `S(ρ_{E'})` of the
  initially pure environment (4.1), and equals `S(W)` for the matrix `W` of (4.2)–(4.3).
* **Coherent information** `I(ρ, E) = S(E(ρ)/tr E(ρ)) − S_e(ρ, E)` (7.3), for every completely
  positive `E` (not necessarily trace-preserving).
* **Entanglement fidelity** by the Kraus-independent form of (6.2):
  `F_e(X, E) = (Σ_{j,k,j',k'} X_{jk} \overline{X_{j'k'}} E(|j⟩⟨j'|)_{kk'}) / tr E(X)`,
  which is `Σᵢ |tr(Aᵢ X)|² / tr E(X)` for any operator-sum form of `E`, and equals (6.1) for a
  density operator `X`. It is defined for every operator `X`, as the continuity lemma (6.14) needs.
-/

variable {a b c r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]

/-- A map from operators on `ℂ^a` to operators on `ℂ^b` (a superoperator). -/
abbrev Op (a b : Type) [Fintype a] [Fintype b] := Matrix a a ℂ → Matrix b b ℂ

/-- A density operator: positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Sec. III, Eqs. (3.3), (3.15): a **quantum operation** — a map with an operator-sum form
`E(X) = Σᵢ Aᵢ X Aᵢ†` whose operators satisfy `Σᵢ Aᵢ†Aᵢ ≤ I` (linear, completely positive,
trace-non-increasing). -/
def IsQuantumOperation (E : Op a b) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Matrix b a ℂ),
    (∀ X, E X = ∑ i, A i * X * (A i)ᴴ) ∧ (1 - ∑ i, (A i)ᴴ * A i).PosSemidef

/-- Sec. III, Eq. (3.4): a **trace-preserving** quantum operation (a channel): an operator-sum
form with `Σᵢ Aᵢ†Aᵢ = I`. -/
def IsChannel (E : Op a b) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Matrix b a ℂ),
    (∀ X, E X = ∑ i, A i * X * (A i)ᴴ) ∧ ∑ i, (A i)ᴴ * A i = 1

/-- The unitary operation `X ↦ U X U†` (3.1). -/
def conjOp (U : Matrix a a ℂ) : Op a a := fun X => U * X * Uᴴ

/-- Von Neumann entropy in bits, `S(ρ) = −tr(ρ log₂ ρ)`, i.e. `Σ_λ −λ log₂ λ` over the eigenvalues
of the Hermitian operator `ρ` (with `0 log 0 = 0`). -/
noncomputable def entropy (ρ : Matrix a a ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog ρ)).re / Real.log 2

/-- A prime: the normalized operator `X / tr X` (3.17). -/
noncomputable def normalize (X : Matrix a a ℂ) : Matrix a a ℂ :=
  (Matrix.trace X)⁻¹ • X

/-- Sec. III, Eq. (3.11): the action of `I_R ⊗ E` on the joint system `R Q` (reference first). -/
def idTensor (r : Type) (E : Op a b) : Matrix (r × a) (r × a) ℂ → Matrix (r × b) (r × b) ℂ :=
  fun X i j => E (fun k l => X (i.1, k) (j.1, l)) i.2 j.2

/-- Sec. III, Eq. (3.10): the canonical purification `|ψ⟩ = Σ (√ρ)_{q r} |r⟩_R |q⟩_Q` of `ρ`, with
reference `R` a copy of `Q`; for a density `ρ`, `tr_R |ψ⟩⟨ψ| = ρ`. -/
noncomputable def purification (ρ : Matrix a a ℂ) : a × a → ℂ :=
  fun p => (cfc Real.sqrt ρ) p.2 p.1

/-- The projector `|ψ⟩⟨ψ|` of the canonical purification. -/
noncomputable def purificationProj (ρ : Matrix a a ℂ) : Matrix (a × a) (a × a) ℂ :=
  vecMulVec (purification ρ) (star (purification ρ))

/-- Sec. IV, Eq. (4.1): the **entropy exchange** `S_e(ρ, E) = S(ρ_{R'Q'})`, the entropy of the
normalized joint state `(I_R ⊗ E)(|ψ⟩⟨ψ|)/tr E(ρ)` (equal to the entropy of the purifying
environment, and to `S(W)` of (4.2)–(4.3)). -/
noncomputable def entropyExchange (ρ : Matrix a a ℂ) (E : Op a b) : ℝ :=
  entropy (normalize (idTensor a E (purificationProj ρ)))

/-- Sec. VII, Eq. (7.3): the **coherent information** `I(ρ, E) = S(E(ρ)/tr E(ρ)) − S_e(ρ, E)`. -/
noncomputable def coherentInfo (ρ : Matrix a a ℂ) (E : Op a b) : ℝ :=
  entropy (normalize (E ρ)) - entropyExchange ρ E

/-- Sec. VI, Eq. (6.2): the **entanglement fidelity**
`F_e(X, E) = Σ_{j,k,j',k'} X_{jk} \overline{X_{j'k'}} E(|j⟩⟨j'|)_{kk'} / tr E(X)`
(`= Σᵢ |tr(Aᵢ X)|² / tr E(X)` for any operator-sum form; equal to
`⟨ψ|(I_R ⊗ E)(|ψ⟩⟨ψ|)|ψ⟩ / tr E(ρ)` of (6.1) for a density `X = ρ`). Defined for every operator
`X`, as used in the continuity lemma (6.14). -/
noncomputable def entFidelity (X : Matrix a a ℂ) (E : Op a a) : ℝ :=
  (∑ j, ∑ k, ∑ j', ∑ k', X j k * star (X j' k') * E (Matrix.single j j' 1) k k').re /
    (Matrix.trace (E X)).re

/-- The trace norm `tr|Δ|`, `|Δ| = √(Δ†Δ)` (Sec. VI, after (6.16)). -/
noncomputable def traceAbs (X : Matrix a a ℂ) : ℝ :=
  (Matrix.trace (cfc Real.sqrt (Xᴴ * X))).re

/-- Binary tensor product of operators `X ⊗ Y` on `ℂ^a ⊗ ℂ^b ≅ ℂ^(a × b)`. -/
def tensorState (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  kroneckerMap (· * ·) X Y

/-- Binary tensor product `E₁ ⊗ E₂` of operations, defined on the operator basis:
`(E₁ ⊗ E₂)(X) = Σ X_{(i,k),(j,l)} E₁(|i⟩⟨j|) ⊗ E₂(|k⟩⟨l|)`. -/
noncomputable def tensorOp {a₁ a₂ b₁ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype a₂]
    [DecidableEq a₂] [Fintype b₁] [Fintype b₂] (E₁ : Op a₁ b₁) (E₂ : Op a₂ b₂) :
    Op (a₁ × a₂) (b₁ × b₂) :=
  fun X => ∑ x : a₁ × a₂, ∑ y : a₁ × a₂,
    X x y • kroneckerMap (· * ·) (E₁ (Matrix.single x.1 y.1 1)) (E₂ (Matrix.single x.2 y.2 1))

/-- Tensor product `⊗ᵢ ρᵢ` of a finite family of operators on `⊗ᵢ ℂ^{aᵢ} ≅ ℂ^(Π i, aᵢ)`. -/
def piTensorState {ι : Type} [Fintype ι] {a : ι → Type} [∀ i, Fintype (a i)]
    (ρ : ∀ i, Matrix (a i) (a i) ℂ) : Matrix (∀ i, a i) (∀ i, a i) ℂ :=
  fun x y => ∏ i, ρ i (x i) (y i)

/-- Tensor product `E₁ ⊗ ⋯ ⊗ Eₙ` of a finite family of operations, defined on the operator basis:
`(⊗ᵢ Eᵢ)(X) = Σ_{x,y} X_{x y} ⊗ᵢ Eᵢ(|xᵢ⟩⟨yᵢ|)`. -/
noncomputable def piTensorOp {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → Type} [∀ i, Fintype (a i)]
    [∀ i, DecidableEq (a i)] [∀ i, Fintype (b i)] (E : ∀ i, Op (a i) (b i)) :
    Op (∀ i, a i) (∀ i, b i) :=
  fun X => ∑ x : (∀ i, a i), ∑ y : (∀ i, a i),
    X x y • (fun u v => ∏ i, E i (Matrix.single (x i) (y i) 1) (u i) (v i))

/-- The `n`-th tensor power `N^{⊗n}` of an operation, acting on `(ℂ^a)^{⊗n} ≅ ℂ^(Fin n → a)`. -/
noncomputable def tensorPow (n : ℕ) (N : Op a b) : Op (Fin n → a) (Fin n → b) :=
  piTensorOp (fun _ : Fin n => N)

/-- Partial trace over the second factor, `tr₂ : ℂ^(a × b) → ℂ^a`. -/
def ptraceRight (X : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun i j => ∑ k, X (i, k) (j, k)

/-- Partial trace over the first factor, `tr₁ : ℂ^(a × b) → ℂ^b`. -/
def ptraceLeft (X : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  fun i j => ∑ k, X (k, i) (k, j)

end BNSNoisyChannel


