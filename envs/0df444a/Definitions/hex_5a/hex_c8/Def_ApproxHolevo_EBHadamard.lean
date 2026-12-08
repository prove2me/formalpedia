-- Prove2me | Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard
-- name    : ApproxHolevo_EBHadamard
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:31.922527+00:00
-- url     : https://prove2.me/theorems/5ac8cf57-ae22-5c8e-a4da-2a169f4b9317
-- title:
--   Entanglement-breaking and Hadamard channels; $\mathrm{EB}$ (Def. III.6), $\mathrm{Had}$ (Def. III.9), $\mathrm{Had}_S$ (Eq. (14)), $\mathrm{Had}_{\deg}$ (Def. III.12)
-- statement:
--   - An operator on $P\otimes Q$ is **separable** if it is a finite sum $\sum_kL_k\otimes R_k$ with $L_k,R_k\ge0$. A channel is **entanglement-breaking** iff its Choi operator $\mathcal N_{AB}$ is separable (p. 8).
--   - **Definition III.6.** $\mathrm{EB}(\mathcal N)$ is the smallest $\varepsilon\in[0,1]$ with $\min_{\mathcal M\in\mathcal E}\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$, $\mathcal E$ the entanglement-breaking channels $A\to B$.
--   - A channel is **Hadamard** if its complementary channel is entanglement-breaking (p. 8). **Definition III.9.** $\mathrm{Had}(\mathcal N)$ is the smallest $\varepsilon\in[0,1]$ with $\min_{\mathcal M\in\mathcal H}\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$.
--   - For an overcomplete set $S=\{|\psi_k\rangle_A\}_{k}$ ($\sum_k|\psi_k\rangle\langle\psi_k|=1_A$, $K=|B|$ vectors, footnote 2): $([\rho]_S)_{kl}=\langle\psi_k|\rho|\psi_l\rangle$; the Hadamard channels $\rho\mapsto\Gamma*[\rho]_S$ (entrywise product, Eqs. (11)-(12)) for $\Gamma\ge0$ with $\Gamma_{kk}=1$ form $\mathcal H_S$; $\mathrm{Had}_S(\mathcal N)=\min_{\mathcal M\in\mathcal H_S}\frac12\|\mathcal N-\mathcal M\|_\diamond$ (Eq. (14)).
--   - **Definition III.12.** For $\mathcal N=\operatorname{Tr}_E(V\cdot V^\dagger)$ with environment $E$ and complementary channel $\mathcal N^c$: $\mathrm{Had}_{\deg}(\mathcal N)$ is the smallest $\varepsilon\in[0,1]$ with $\min_{\mathcal D\in\mathcal E(B\to E)}\frac12\|\mathcal N^c-\mathcal D\circ\mathcal N\|_\diamond\le\varepsilon$.
--
--   **Formalization Note** The parameters are real `sInf`s of $\{\varepsilon\in[0,1]:\dots\}$; for a channel these sets contain $1$ (any two channels have $\frac12\|\cdot\|_\diamond\le1$), so they are nonempty and bounded below by $0$, and the infimum is the smallest such $\varepsilon$. $\mathrm{Had}_S$ is the `sInf` of the distances to $\mathcal H_S$ (nonempty: $\Gamma=1$). Being Hadamard is asserted through one Stinespring dilation; complementary channels of different dilations differ by an isometry on the output, which preserves entanglement breaking. (12) prints $\Gamma^\dagger*[\rho]_S$ while (11) gives $\Gamma^T*[\rho]_S$; for Hermitian $\Gamma\ge0$ with unit diagonal (a transpose-closed set) all give the same $\mathcal H_S$, and the definition uses $\Gamma*[\rho]_S$ as in $O^\Gamma$ of (15). $\mathrm{Had}_{\deg}$ takes the dilation $V$ as data.
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, p. 8, Definition III.6; pp. 8-9, Eqs. (11)-(14), Definition III.9; p. 10, Definition III.12

import Mathlib
import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels

/-!
# Entanglement-breaking and Hadamard channels and their approximation parameters

arXiv:1709.01111v3: entanglement-breaking channels and Definition III.6 (p. 8), Hadamard channels,
Eqs. (11)-(12) (pp. 8-9), Definition III.9 and `Had_S`, Eq. (14) (p. 9), Definition III.12
(p. 10).
-/

noncomputable section

namespace ApproxHolevo

open Matrix
open scoped ComplexOrder

/-- An operator on `P ⊗ Q` is separable: a finite sum `∑ₖ Pₖ ⊗ Qₖ` of tensor products of positive
semidefinite operators. -/
def IsSeparable {P Q : Type} [Fintype P] [Fintype Q] (Z : Matrix (P × Q) (P × Q) ℂ) : Prop :=
  ∃ (r : ℕ) (L : Fin r → Matrix P P ℂ) (R : Fin r → Matrix Q Q ℂ),
    (∀ k, (L k).PosSemidef ∧ (R k).PosSemidef) ∧
      Z = ∑ k, Matrix.kroneckerMap (· * ·) (L k) (R k)

/-- `N : A → B` is entanglement-breaking (p. 8): its Choi operator `N_{AB}` is separable
(equivalently `(id_R ⊗ N)(ρ_{RA})` is separable for every `R` and every state `ρ_{RA}`). -/
def IsEntanglementBreaking {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : Prop :=
  IsSeparable (choi N)

/-- **Definition III.6.** The entanglement-breaking parameter `EB(N)`, the smallest `ε ∈ [0, 1]`
such that `min_{M ∈ E(A→B)} ½‖N − M‖⋄ ≤ ε`, with `E(A→B)` the entanglement-breaking channels. -/
def ebParam {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ ∃ M : Matrix A A ℂ → Matrix B B ℂ,
    IsChannel M ∧ IsEntanglementBreaking M ∧ (1 / 2 : ℝ) * dnorm (N - M) ≤ ε}

/-- `M : A → B` is a Hadamard channel (p. 8): it is a channel and the complementary channel
`Tr_B(V · V†)` of a Stinespring dilation `V : A → B ⊗ E` of `M` is entanglement-breaking
(complementary channels are unique up to an isometry on the output, which preserves this). -/
def IsHadamard {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix A A ℂ → Matrix B B ℂ) : Prop :=
  IsChannel M ∧ ∃ (k : ℕ) (V : Matrix (B × Fin k) A ℂ),
    IsStinespring V M ∧ IsEntanglementBreaking (complMap V)

/-- **Definition III.9.** The Hadamard parameter `Had(N)`, the smallest `ε ∈ [0, 1]` such that
`min_{M ∈ H} ½‖N − M‖⋄ ≤ ε`, with `H` the Hadamard channels `A → B`. -/
def hadParam {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ ∃ M : Matrix A A ℂ → Matrix B B ℂ,
    IsHadamard M ∧ (1 / 2 : ℝ) * dnorm (N - M) ≤ ε}

/-- `S = {|ψ_k⟩_A}_{k ∈ B}` is an overcomplete set of vectors on `H_A`: `∑_k |ψ_k⟩⟨ψ_k| = 1_A`
(p. 9; `K = |B|` vectors, footnote 2). -/
def IsOvercomplete {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (ψ : B → A → ℂ) :
    Prop :=
  ∑ k, Matrix.vecMulVec (ψ k) (star (ψ k)) = 1

/-- The matrix representation `[ρ]_S` of `ρ` with respect to `S`: `([ρ]_S)_{kl} = ⟨ψ_k|ρ|ψ_l⟩`. -/
def matRep {A B : Type} [Fintype A] (ψ : B → A → ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  Matrix.of fun k l => ∑ i, ∑ j, star (ψ k i) * ρ i j * ψ l j

/-- The Hadamard channel `ρ ↦ Γ ∗ [ρ]_S` of Eqs. (11)-(12) (Hadamard = entrywise product), for
`Γ ≥ 0` with `Γ_kk = 1` (the Gram matrix of unit vectors `|ϕ_k⟩_E`). -/
def hadamardMap {A B : Type} [Fintype A] (ψ : B → A → ℂ) (Γ : Matrix B B ℂ)
    (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  Matrix.of fun k l => Γ k l * matRep ψ ρ k l

/-- The admissible Gram matrices: `Γ ≥ 0` with `Γ_kk = 1` for all `k` (p. 9). -/
def IsUnitGram {B : Type} [Fintype B] (Γ : Matrix B B ℂ) : Prop :=
  Γ.PosSemidef ∧ ∀ k, Γ k k = 1

/-- The parameter `Had_S(N) = min_{M ∈ H_S} ½‖N − M‖⋄` (Eq. (14)), where
`H_S = {ρ ↦ Γ ∗ [ρ]_S : Γ ≥ 0, Γ_kk = 1}`. -/
def hadSParam {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ψ : B → A → ℂ) (N : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sInf {t : ℝ | ∃ Γ : Matrix B B ℂ, IsUnitGram Γ ∧ t = (1 / 2 : ℝ) * dnorm (N - hadamardMap ψ Γ)}

/-- **Definition III.12.** For a channel `N = Tr_E(V · V†)` with Stinespring dilation
`V : A → B ⊗ E` (environment `E`) and complementary channel `N^c = Tr_B(V · V†)`: the Hadamard
parameter `Had_deg(N)`, the smallest `ε ∈ [0, 1]` such that
`min_{D ∈ E(B→E)} ½‖N^c − D ∘ N‖⋄ ≤ ε`, with `E(B→E)` the entanglement-breaking channels. -/
def hadDegParam {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ ∃ D : Matrix B B ℂ → Matrix E E ℂ,
    IsChannel D ∧ IsEntanglementBreaking D ∧
      (1 / 2 : ℝ) * dnorm (complMap V - D ∘ stineMap V) ≤ ε}

end ApproxHolevo


