-- Prove2me | Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
-- name    : NoisyStorageOT_CQ
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:51.326388+00:00
-- url     : https://prove2.me/theorems/2cc5d8e2-682a-56ab-b2c9-3e2c59f3bdbc
-- title:
--   cq-states, the non-uniformity $d(X|\rho_E)$ (Eq. (1)) and the guessing probability $P_g(X|\rho_E)$ (Lemma 1)
-- statement:
--   Let $\mathcal X$ be a finite set and $E$ a finite-dimensional system. A cq-state $\rho_{XE}=\sum_{x\in\mathcal X}P_X(x)|x\rangle\langle x|\otimes\rho^x_E$ is given by its blocks $\sigma_x=P_X(x)\rho^x_E$: positive semidefinite operators on $E$ with $\sum_x\mathrm{Tr}\,\sigma_x=1$.
--
--   1. The reduced state is $\rho_E=\sum_x\sigma_x$, and $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\sigma_x$ is block diagonal.
--   2. **Eq. (1).** The non-uniformity of $X$ given $\rho_E$ is $d(X|\rho_E)=\tfrac12\big\|\tfrac{I}{|\mathcal X|}\otimes\rho_E-\rho_{XE}\big\|_{tr}$, with $\|A\|_{tr}=\mathrm{Tr}\sqrt{A^\dagger A}$.
--   3. A POVM with outcomes in $\mathcal X$ is a family $M_x\succeq0$ with $\sum_xM_x=I$.
--   4. **Lemma 1.** The guessing probability is $P_g(X|\rho_E)=\sup_M\sum_xP_X(x)\,\mathrm{Tr}(M_x\rho^x_E)=\sup_M\sum_x\mathrm{Tr}(M_x\sigma_x)$, over all POVMs with outcomes in $\mathcal X$.
--   5. Conditioning on further classical information $Y$ means that $Y$ is a classical register in front of $E$. From a finite probability space $\Omega$ with weights $p_\omega$, a secret $X(\omega)$, a classical register $Y(\omega)$ and a quantum state $\rho_\omega$, the cq-state of $X$ against $(Y,E)$ has blocks $\sigma_x=\sum_{\omega:X(\omega)=x}p_\omega|Y(\omega)\rangle\langle Y(\omega)|\otimes\rho_\omega$. Its non-uniformity is $d(X|Y\rho_E)$.
--   6. $A_1\otimes\cdots\otimes A_n$ denotes the tensor product of operators on registers $D_1,\dots,D_n$, indexed by $\prod_iD_i$.
--
--   **Formalization Note.** The trace norm is the published `WildeQIT.traceNorm` (the full norm), and the factor $\tfrac12$ of Eq. (1) is written explicitly. The block form needs no division at outcomes of probability $0$. For a cq-state the set in the supremum defining $P_g$ is nonempty and bounded by $1$, and the supremum is attained, so `sSup` is the true maximum.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. I, Eq. (1), p. 2, and Lemma 1, p. 3

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

/-!
# cq-states, non-uniformity `d(X|ρ_E)` and guessing probability `P_g(X|ρ_E)`

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

* Sec. I, Eq. (1), p. 2: for a cq-state `ρ_XE = ∑_{x∈𝒳} P_X(x)|x⟩⟨x| ⊗ ρ^x_E` with `𝒳` finite and
  `ρ_E = ∑_x P_X(x) ρ^x_E`, the non-uniformity is
  `d(X|ρ_E) := ½ ‖ I/|𝒳| ⊗ ρ_E − ∑_x P_X(x)|x⟩⟨x| ⊗ ρ^x_E ‖_tr`, `‖A‖_tr = Tr √(A†A)`.
* Lemma 1, p. 3: `P_g(X|ρ_E) = sup_M ∑_x P_X(x) Tr(M_x ρ^x_E)`, the supremum over POVMs
  `{M_x}_{x∈𝒳}` (guess `x` from the outcome).

A cq-state is given by its *blocks* `σ x = P_X(x) ρ^x_E` (positive semidefinite, total trace 1);
this is the same object and needs no division at outcomes of probability `0`. Further classical
registers that are conditioned on (`d(X|Y ρ_E)`) are part of the side system as a classical
register `𝒴` in front of `E` (`cqOfEnsemble`). The trace norm is the published full norm
`WildeQIT.traceNorm` (no factor ½); the factor ½ of Eq. (1) is written explicitly.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

/-- A POVM on the system `E` with outcomes in the finite set `𝒳`: every `M x ⪰ 0` and
`∑_x M x = I`. -/
def IsPOVM {𝒳 E : Type} [Fintype 𝒳] [Fintype E] [DecidableEq E]
    (M : 𝒳 → Matrix E E ℂ) : Prop :=
  (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1

/-- A cq-state on `𝒳 ⊗ E` given by its blocks `σ x = P_X(x) ρ^x_E`: every block is positive
semidefinite and the total trace is `1` (so `P_X(x) = Tr σ x` is a probability distribution). -/
def IsCQState {𝒳 E : Type} [Fintype 𝒳] [Fintype E] (σ : 𝒳 → Matrix E E ℂ) : Prop :=
  (∀ x, (σ x).PosSemidef) ∧ ∑ x, (σ x).trace = 1

/-- The reduced state `ρ_E = ∑_x P_X(x) ρ^x_E` of a cq-state given by its blocks. -/
def marginalE {𝒳 E : Type} [Fintype 𝒳] (σ : 𝒳 → Matrix E E ℂ) : Matrix E E ℂ :=
  ∑ x, σ x

/-- The operator `ρ_XE = ∑_x |x⟩⟨x| ⊗ σ x` on `𝒳 ⊗ E` (block diagonal in the classical basis). -/
def cqOperator {𝒳 E : Type} [DecidableEq 𝒳] (σ : 𝒳 → Matrix E E ℂ) :
    Matrix (𝒳 × E) (𝒳 × E) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then σ p.1 p.2 q.2 else 0

/-- **Eq. (1).** The non-uniformity `d(X|ρ_E) = ½ ‖ I/|𝒳| ⊗ ρ_E − ρ_XE ‖_tr` of the cq-state with
blocks `σ x = P_X(x) ρ^x_E`. -/
noncomputable def nonUniformity {𝒳 E : Type} [Fintype 𝒳] [DecidableEq 𝒳] [Fintype E]
    [DecidableEq E] (σ : 𝒳 → Matrix E E ℂ) : ℝ :=
  (1 / 2 : ℝ) * WildeQIT.traceNorm
    ((((Fintype.card 𝒳 : ℂ)⁻¹) • (1 : Matrix 𝒳 𝒳 ℂ)) ⊗ₖ marginalE σ - cqOperator σ)

/-- **Lemma 1 (definition of `P_g`).** The guessing probability
`P_g(X|ρ_E) = sup_M ∑_x Tr(M_x σ x) = sup_M ∑_x P_X(x) Tr(M_x ρ^x_E)`, the supremum over all POVMs
`{M_x}_{x∈𝒳}` on `E`. For a cq-state the set is nonempty and bounded by `1`, and the supremum is
attained (the POVMs form a compact set). -/
noncomputable def guessProb {𝒳 E : Type} [Fintype 𝒳] [Fintype E] [DecidableEq E]
    (σ : 𝒳 → Matrix E E ℂ) : ℝ :=
  sSup {p : ℝ | ∃ M : 𝒳 → Matrix E E ℂ, IsPOVM M ∧ p = ∑ x, ((M x * σ x).trace).re}

/-- The classical basis projector `|y⟩⟨y|` on the register `𝒴`. -/
def cproj {𝒴 : Type} [DecidableEq 𝒴] (y : 𝒴) : Matrix 𝒴 𝒴 ℂ :=
  Matrix.of fun a b => if a = y ∧ b = y then 1 else 0

/-- The cq-state of a secret `X` against side information `(Y, E)`, produced from a finite
probability space `Ω` with weights `p ω`: the classical value `X ω`, the classical register
`Y ω` handed to the adversary and the adversary's quantum state `ρ ω`. Its block at `x` is
`∑_{ω : X ω = x} p ω · |Y ω⟩⟨Y ω| ⊗ ρ ω` on `𝒴 ⊗ E`, so `nonUniformity (cqOfEnsemble p X Y ρ)` is
`d(X | Y ρ_E)`. -/
noncomputable def cqOfEnsemble {Ω 𝒳 𝒴 E : Type} [Fintype Ω] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (p : Ω → ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ρ : Ω → Matrix E E ℂ) :
    𝒳 → Matrix (𝒴 × E) (𝒴 × E) ℂ :=
  fun x => ∑ ω, if X ω = x then ((p ω : ℂ) • (cproj (Y ω) ⊗ₖ ρ ω)) else 0

/-- The tensor product `A_1 ⊗ ⋯ ⊗ A_n` of operators on the registers `D i`, an operator on
`∏_i D i` with entries `∏_i (A i)_{a_i b_i}`. -/
def piTensor {n : ℕ} {D : Fin n → Type} (A : (i : Fin n) → Matrix (D i) (D i) ℂ) :
    Matrix ((i : Fin n) → D i) ((i : Fin n) → D i) ℂ :=
  Matrix.of fun a b => ∏ i, A i (a i) (b i)

end NoisyStorageOT


