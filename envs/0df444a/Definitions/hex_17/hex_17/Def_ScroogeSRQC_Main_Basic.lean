-- Prove2me | Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
-- name    : ScroogeSRQC_Main_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:19.103746+00:00
-- url     : https://prove2.me/theorems/171741e2-6b77-522d-a059-264698dee45c
-- title:
--   Qubit registers, output distributions, marginals, conditionals, entropies and $k$-copy moments
-- statement:
--   This module fixes the classical and quantum notation of the paper for a register of qubits $Q$ (a finite set). A computational basis state is an assignment $x\in\{0,1\}^Q$, and a vector of the register is a function $\{0,1\}^Q\to\mathbb C$.
--
--   1. For a probability distribution $p$ on $\{0,1\}^Q$ and $S\subseteq Q$, the **marginal** is $p_S(x_S)=\sum_{x':x'_S=x_S}p(x')$, and the **conditional** is $p_{S|T}(x_S|x_T)=p_{S\cup T}(x_Sx_T)/p_T(x_T)$.
--   2. The **Shannon entropy** of a marginal is $H(S)=-\sum_{x_S}p_S(x_S)\log_2p_S(x_S)$ and the **mutual information** between disjoint $S,T$ is $I(S;T)=H(S)+H(T)-H(S\cup T)$ (Eq. (C29)).
--   3. For an operator $\rho$ the **output distribution** is $P^\rho(x)=\langle x|\rho|x\rangle$; for a vector $\psi$ it is $|\langle x|\psi\rangle|^2$. A **density matrix** is positive semidefinite with trace one; $|v\rangle\langle v|$ is the rank-one operator of $v$, and $\operatorname{tr}_{Q\setminus S}$ is the partial trace keeping $S$.
--   4. With $\lambda_i$ the eigenvalues of $\rho$: the **min-entropy** $S_\infty(\rho)=-\log_2\|\rho\|_\infty=-\log_2\max_i\lambda_i$, the **von Neumann entropy** $S(\rho)=-\sum_i\lambda_i\log_2\lambda_i$, and the **Rényi entropy**
--   $$S_\alpha(\rho)=\frac{1}{1-\alpha}\log_2\operatorname{tr}\rho^\alpha\qquad(\alpha\neq1),\qquad S_1(\rho)=S(\rho),$$
--   so that $\operatorname{tr}\rho^\ell=2^{-(\ell-1)S_\ell(\rho)}$ (Eq. (A11)).
--   5. For a $k$-copy operator $O$ on $\mathcal H^{\otimes k}$ and a vector $\psi$, the **$k$-th moment functional** is $\operatorname{tr}(O\,|\psi\rangle\langle\psi|^{\otimes k})=\langle\psi^{\otimes k}|O|\psi^{\otimes k}\rangle$ (Eq. (3)).
--
--   These objects are shared by every statement of the mission.
--
--   **Formalization Note** Conditionals are divisions in $\mathbb R$, which return $0$ when the conditioning probability vanishes; every conditional in the mission is weighted by a probability that is then $0$. All logarithms are base 2. Eigenvalues are those of the Hermitian matrix (the density matrices of the mission are Hermitian).
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, PDF p. 2 (output distribution, marginals, conditionals), p. 9 Eq. (14), p. 12 (Rényi and min-entropy, after (A6)), p. 13 ($P^\rho$, $P^\rho_A$), p. 37 Eq. (C29) (mutual information), p. 50 (von Neumann entropy)

import Mathlib

/-!
# Qubit registers, output distributions, marginals, conditionals, states and entropies

Y. Liu, M. McGinley, T. Schuster, D. Gosset, *Conditional dependence and Scrooge ensembles in
shallow random quantum circuits*, arXiv:2608.12255v1: PDF p. 2 (output distribution, marginals,
conditionals), p. 9 Eq. (14) (L1 distance), p. 12 (Rényi and min-entropies, `S∞(ρ) = -log‖ρ‖∞`),
p. 13 (`P^ρ(x) = ⟨x|ρ|x⟩`, marginals `P^ρ_A`), p. 50 (von Neumann entropy).

A register of qubits is a finite type `Q`; a computational basis state is an assignment
`x : Q → Bool`; a vector of the register is a function `(Q → Bool) → ℂ`. All logarithms in
entropies are base 2.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Assignments, gluing and restriction -/

/-- Glue the assignment `y` of the qubits of `S` into the total assignment `x`: the result agrees
with `y` on `S` and with `x` off `S`. -/
def glue {Q : Type} [DecidableEq Q] (x : Q → Bool) (S : Finset Q) (y : ↥S → Bool) : Q → Bool :=
  fun q => if h : q ∈ S then y ⟨q, h⟩ else x q

/-- The restriction of a total assignment to the qubits of `S`. -/
def restr {Q : Type} (S : Finset Q) (x : Q → Bool) : ↥S → Bool := fun q => x q

/-- The assignment of the whole register obtained from an assignment `a` of `S` and an
assignment `c` of the complement of `S`. -/
def extend {Q : Type} [DecidableEq Q] [Fintype Q] (S : Finset Q) (a : ↥S → Bool)
    (c : ↥(Sᶜ) → Bool) : Q → Bool :=
  fun q => if h : q ∈ S then a ⟨q, h⟩ else c ⟨q, Finset.mem_compl.mpr h⟩

/-! ## Classical distributions on assignments -/

/-- The marginal probability `p_S(x_S) = Σ_{x' : x'|_S = x|_S} p(x')` of the pattern of `x` on
`S` (PDF p. 2: "marginals of which we write as `p_C(x_C)`"). Only the values of `x` on `S`
matter. -/
def marg {Q : Type} [Fintype Q] [DecidableEq Q] (p : (Q → Bool) → ℝ) (S : Finset Q)
    (x : Q → Bool) : ℝ :=
  ∑ x' : Q → Bool, if (∀ q ∈ S, x' q = x q) then p x' else 0

/-- The conditional probability `p_{S|T}(x_S | x_T) = p_{S∪T}(x_S x_T) / p_T(x_T)` of the pattern
of `x` on `S` given its pattern on `T` (PDF p. 2: `p_{AC|B} := p_{ABC}/p_B`). When
`p_T(x_T) = 0` Lean's division returns `0`; every use of a conditional in this mission is
weighted by a probability that vanishes in that case. -/
def cond {Q : Type} [Fintype Q] [DecidableEq Q] (p : (Q → Bool) → ℝ) (S T : Finset Q)
    (x : Q → Bool) : ℝ :=
  marg p (S ∪ T) x / marg p T x

/-- The Shannon entropy in bits of the marginal of `p` on `S`:
`H(S) = -Σ_{x_S} p_S(x_S) log₂ p_S(x_S)` (with `0 log 0 = 0`). -/
def shannonMarg {Q : Type} [Fintype Q] [DecidableEq Q] (p : (Q → Bool) → ℝ) (S : Finset Q) : ℝ :=
  -∑ y : ↥S → Bool,
      (marg p S (glue (fun _ => false) S y)) * Real.logb 2 (marg p S (glue (fun _ => false) S y))

/-- The (classical) mutual information `I(S;T) = H(S) + H(T) - H(S ∪ T)` in bits of the
distribution `p` between the disjoint qubit sets `S` and `T` (PDF p. 37, Eq. (C29)). -/
def mutualInfo {Q : Type} [Fintype Q] [DecidableEq Q] (p : (Q → Bool) → ℝ) (S T : Finset Q) : ℝ :=
  shannonMarg p S + shannonMarg p T - shannonMarg p (S ∪ T)

/-! ## Vectors, projectors and output distributions of quantum states -/

/-- The computational basis vector `|x⟩`. -/
def ket {ι : Type} [DecidableEq ι] (x : ι) : ι → ℂ := Pi.single x 1

/-- The all-zero assignment `0^Q`. -/
def zeroAssign (Q : Type) : Q → Bool := fun _ => false

/-- The rank-one operator `|v⟩⟨v|`, with entries `v_i · conj(v_j)`. -/
def proj {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ := fun i j => v i * star (v j)

/-- The Euclidean norm squared `‖v‖² = Σ_i |v_i|²`. -/
def normSq {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- The output distribution `P^ρ(x) = ⟨x|ρ|x⟩` of an operator `ρ` on a register `Q` in the
computational basis (PDF p. 13), as a real number. -/
def outDist {Q : Type} (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) : (Q → Bool) → ℝ :=
  fun x => (ρ x x).re

/-- The output distribution `|⟨x|ψ⟩|²` of a vector `ψ` (PDF p. 2: `p(x) = |⟨x|U|0^n⟩|²`). -/
def vecDist {Q : Type} (ψ : (Q → Bool) → ℂ) : (Q → Bool) → ℝ :=
  fun x => Complex.normSq (ψ x)

/-- A density matrix: positive semidefinite of trace one. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial trace keeping the qubits of `S`: `(tr_{Sᶜ} M)_{a a'} = Σ_c M_{(a,c),(a',c)}`. -/
def reduce {Q : Type} [Fintype Q] [DecidableEq Q] (S : Finset Q)
    (M : Matrix (Q → Bool) (Q → Bool) ℂ) : Matrix (↥S → Bool) (↥S → Bool) ℂ :=
  fun a a' => ∑ c : ↥(Sᶜ) → Bool, M (extend S a c) (extend S a' c)

/-! ## Entropies (base 2) -/

/-- The eigenvalues of a Hermitian matrix (`0` for a non-Hermitian input, which never occurs for
the density matrices of this mission). -/
def eigs {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ι → ℝ :=
  if h : ρ.IsHermitian then h.eigenvalues else 0

/-- The operator norm `‖ρ‖∞` of a positive semidefinite `ρ`: its largest eigenvalue. -/
def lamMax {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  ⨆ i, eigs ρ i

/-- The **min-entropy** `S∞(ρ) = -log₂ ‖ρ‖∞` (PDF p. 12, after (A6)). -/
def minEntropy {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  -Real.logb 2 (lamMax ρ)

/-- The **von Neumann entropy** `S(ρ) = -tr ρ log₂ ρ = -Σ_i λ_i log₂ λ_i` (PDF p. 50). -/
def vonNeumann {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  -∑ i, eigs ρ i * Real.logb 2 (eigs ρ i)

/-- The **Rényi entropy** `S_α(ρ) = (1-α)⁻¹ log₂ tr ρ^α` for `α ≠ 1` (PDF p. 12, after (A6);
`tr ρ^ℓ = 2^{-(ℓ-1) S_ℓ(ρ)}`, Eq. (A11)), and the von Neumann entropy at `α = 1` (its limit). -/
def renyi {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  if α = 1 then vonNeumann ρ
  else (1 - α)⁻¹ * Real.logb 2 (∑ i, Real.rpow (eigs ρ i) α)

/-! ## k-copy operators -/

/-- The amplitude of the `k`-fold tensor power `|ψ⟩^{⊗k}` at the word `a : Fin k → ι`. -/
def tensorPowVec {ι : Type} (k : ℕ) (ψ : ι → ℂ) : (Fin k → ι) → ℂ :=
  fun a => ∏ c, ψ (a c)

/-- The `k`-th moment functional `tr(O |ψ⟩⟨ψ|^{⊗k}) = ⟨ψ^{⊗k}|O|ψ^{⊗k}⟩` of a `k`-copy operator
`O` (PDF p. 3, Eq. (3)), as a real number (it is real for Hermitian `O`). -/
def kMoment {ι : Type} [Fintype ι] (k : ℕ) (O : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (ψ : ι → ℂ) : ℝ :=
  (∑ a, ∑ b, star (tensorPowVec k ψ a) * O a b * tensorPowVec k ψ b).re

end ScroogeSRQC.Main


