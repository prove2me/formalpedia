-- Prove2me | Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
-- name    : WolfBosonicCap_Composite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:10.024227+00:00
-- url     : https://prove2.me/theorems/d3a12235-0785-5083-86eb-9e77169f80c6
-- title:
--   Composite modes, $(T\otimes\mathrm{id})(\psi)$, covariance blocks, tensor products of channels and reduced states
-- statement:
--   1. **Bipartite systems.** The modes $A\sqcup B$ have Fock space $\ell^2(\mathbb N^{A\sqcup B})\cong\ell^2(\mathbb N^A\times\mathbb N^B)$. For a map $T$ on the modes $A$, $(T\otimes\mathrm{id})(\psi)$ applies $T$ to every block of $\psi$ (published `tensorApply`).
--   2. **Phase-space blocks.** $\xi\oplus\eta\in\mathbb R^{2(N_A+N_B)}$ is the direct sum of phase-space vectors. A matrix $\Gamma$ on the phase space of $A\sqcup B$ has blocks $\Gamma=\begin{pmatrix}\Gamma_A&\Gamma_C\\ \cdot&\Gamma_B\end{pmatrix}$, with $\Gamma_C$ having rows in $A$ and columns in $B$.
--   3. **Tensor products of channels.** For channels $T_i$ from the modes $M_i$ to $M'_i$ ($i<k$), $\bigotimes_iT_i$ is the channel $P$ on the modes $\bigsqcup_iM_i$ with $P(\bigotimes_i\rho_i)=\bigotimes_iT_i(\rho_i)$ for all trace-class $\rho_i$. Such a $P$ exists, and it is unique on trace-class operators because products span a trace-norm dense set. The tensor power $T^{\otimes n}$ is the case of $n$ copies of $T$.
--   4. **Reduced states.** $\rho_i=\operatorname{tr}_{\neq i}\rho$ is the partial trace over all modes not in $M_i$.
--
--   **Formalization Note** `tensorCh T` is a chosen $P$ with the product property and is $0$ if none exists; for channels one always exists.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 1 (bipartite CM), p. 2 (ρ_T = (T ⊗ id)(ψ)), p. 3 (⊗ᵢTᵢ, T^{⊗n}, reduced states ρᵢ)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace

/-!
# Composite bosonic systems, local channels, tensor products of channels, reduced states

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
p. 1 (bipartite CM `Γ = (Γ_A Γ_C; Γ_Cᵀ Γ_B)`), p. 2 (`ρ_T = (T ⊗ id)(ψ)`), p. 3 (`⊗ᵢ Tᵢ`,
`T^{⊗n}`, reduced states `ρᵢ`).

* Modes `A ⊕ B`: `splitOp` / `joinOp` identify `Op (A ⊕ B)` with operators on
  `ℓ²(Fock A × Fock B)` (the completed tensor product), via `(A ⊕ B → ℕ) ≃ (A → ℕ) × (B → ℕ)`.
* `applyFirst T ψ = (T ⊗ id)(ψ)` for a map `T` on the first group of modes (published
  `Dependency50.P33.tensorApply`, which acts on every block).
* `phaseSum ξ η = ξ ⊕ η ∈ ℝ^{2(N_A+N_B)}`; `blockA`, `blockB`, `blockC` are the blocks
  `Γ_A`, `Γ_B`, `Γ_C` of a matrix on `Phase (A ⊕ B)`.
* Finite families: modes `Σ i, M i`; `tensorFamilyOp ρ = ⊗ᵢ ρᵢ`; `IsTensorChannel T P`: `P` is a
  channel with `P(⊗ᵢ ρᵢ) = ⊗ᵢ Tᵢ(ρᵢ)` for all trace-class `ρᵢ`; `tensorCh T = ⊗ᵢ Tᵢ` (a chosen such
  `P`; product operators span a trace-norm dense set and channels are trace-norm continuous, so
  `P` is unique on trace-class operators, and it exists when every `Tᵢ` is a channel);
  `tensorPow T n = T^{⊗n}`.
* `marginal i ρ = ρᵢ`, the reduced state on the modes of `Tᵢ` (partial trace over the others).
-/

noncomputable section

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel tensorApply)

namespace WolfBosonicCap

attribute [local instance] Classical.propDecidable

/-- `(A ⊕ B → ℕ) ≃ (A → ℕ) × (B → ℕ)`. -/
def sumFockEquiv (A B : Type) : Fock (A ⊕ B) ≃ Fock A × Fock B :=
  Equiv.sumArrowEquivProdArrow A B ℕ

/-- An operator on the modes `A ⊕ B` as an operator on `ℓ²(Fock A × Fock B)`. -/
def splitOp {A B : Type} (ρ : Op (A ⊕ B)) : Matrix (Fock A × Fock B) (Fock A × Fock B) ℂ :=
  Matrix.reindex (sumFockEquiv A B) (sumFockEquiv A B) ρ

/-- Inverse of `splitOp`. -/
def joinOp {A B : Type} (X : Matrix (Fock A × Fock B) (Fock A × Fock B) ℂ) : Op (A ⊕ B) :=
  Matrix.reindex (sumFockEquiv A B).symm (sumFockEquiv A B).symm X

/-- `(T ⊗ id)(ψ)` for a map `T` from the modes `A` to the modes `A'`, acting on the first group of
modes of a state of `A ⊕ B`. -/
def applyFirst {A A' B : Type} (T : Op A → Op A') (ψ : Op (A ⊕ B)) : Op (A' ⊕ B) :=
  joinOp (tensorApply T (splitOp ψ))

/-- The direct sum `ξ ⊕ η` of phase-space vectors of `A` and `B`. -/
def phaseSum {A B : Type} (ξ : Phase A → ℝ) (η : Phase B → ℝ) : Phase (A ⊕ B) → ℝ :=
  fun p => Sum.elim (fun a => ξ (a, p.2)) (fun b => η (b, p.2)) p.1

/-- Embedding of the phase-space coordinates of `A` into those of `A ⊕ B`. -/
def inlPhase {A B : Type} (p : Phase A) : Phase (A ⊕ B) := (Sum.inl p.1, p.2)

/-- Embedding of the phase-space coordinates of `B` into those of `A ⊕ B`. -/
def inrPhase {A B : Type} (p : Phase B) : Phase (A ⊕ B) := (Sum.inr p.1, p.2)

/-- The block `Γ_A` (rows and columns of `A`). -/
def blockA {A B : Type} (Γ : Matrix (Phase (A ⊕ B)) (Phase (A ⊕ B)) ℝ) :
    Matrix (Phase A) (Phase A) ℝ := Γ.submatrix inlPhase inlPhase

/-- The block `Γ_B` (rows and columns of `B`). -/
def blockB {A B : Type} (Γ : Matrix (Phase (A ⊕ B)) (Phase (A ⊕ B)) ℝ) :
    Matrix (Phase B) (Phase B) ℝ := Γ.submatrix inrPhase inrPhase

/-- The off-diagonal block `Γ_C` (rows of `A`, columns of `B`). -/
def blockC {A B : Type} (Γ : Matrix (Phase (A ⊕ B)) (Phase (A ⊕ B)) ℝ) :
    Matrix (Phase A) (Phase B) ℝ := Γ.submatrix inlPhase inrPhase

variable {k : ℕ} {M M' : Fin k → Type}

/-- The tensor product `⊗ᵢ ρᵢ` of operators on the modes `M i`, an operator on the modes
`Σ i, M i`: `⟨m|⊗ᵢρᵢ|m'⟩ = ∏ᵢ ⟨m|_{M i} ρᵢ |m'⟩_{M i}`. -/
def tensorFamilyOp (ρ : ∀ i, Op (M i)) : Op (Σ i, M i) :=
  fun m m' => ∏ i, ρ i (fun j => m ⟨i, j⟩) (fun j => m' ⟨i, j⟩)

/-- `P` is the tensor product channel `⊗ᵢ Tᵢ`: a channel with `P(⊗ᵢ ρᵢ) = ⊗ᵢ Tᵢ(ρᵢ)` for all
trace-class `ρᵢ`. -/
def IsTensorChannel (T : ∀ i, Op (M i) → Op (M' i)) (P : Op (Σ i, M i) → Op (Σ i, M' i)) :
    Prop :=
  IsTraceClassChannel P ∧ ∀ ρ : ∀ i, Op (M i), (∀ i, IsTraceClass (ρ i)) →
    P (tensorFamilyOp ρ) = tensorFamilyOp (fun i => T i (ρ i))

/-- The tensor product channel `⊗ᵢ Tᵢ` (a choice of `P` with `IsTensorChannel T P`; the zero map
if there is none). -/
def tensorCh (T : ∀ i, Op (M i) → Op (M' i)) : Op (Σ i, M i) → Op (Σ i, M' i) :=
  if h : ∃ P, IsTensorChannel T P then h.choose else fun _ => 0

/-- The tensor power `T^{⊗n}`, one use of `T` on each of `n` copies of the modes. -/
def tensorPow {A A' : Type} (T : Op A → Op A') (n : ℕ) :
    Op (Σ _ : Fin n, A) → Op (Σ _ : Fin n, A') :=
  tensorCh (fun _ : Fin n => T)

/-- Glue occupation numbers of the modes `M i` and of the other modes into a basis label of
`Σ j, M j`. -/
def glue (i : Fin k) (a : Fock (M i)) (r : ∀ j : {j : Fin k // j ≠ i}, Fock (M j)) :
    Fock (Σ j, M j) :=
  fun x => if h : x.1 = i then a (cast (congrArg M h) x.2) else r ⟨x.1, h⟩ x.2

/-- The reduced state `ρᵢ = tr_{≠i} ρ` on the modes `M i`. -/
def marginal (i : Fin k) (ρ : Op (Σ j, M j)) : Op (M i) :=
  fun a a' => ∑' r : (∀ j : {j : Fin k // j ≠ i}, Fock (M j)), ρ (glue i a r) (glue i a' r)

end WolfBosonicCap


