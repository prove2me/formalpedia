-- Prove2me | Definitions.hex_8d.hex_b6.Def_QMarkovRobust_Basic
-- name    : QMarkovRobust_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:54.979319+00:00
-- url     : https://prove2.me/theorems/8db60039-7fca-5dba-bef4-f189caec8b79
-- title:
--   Von Neumann entropy, relative entropy, Shannon entropy, marginals and conditional mutual information (bits)
-- statement:
--   All systems are finite-dimensional; a system is $\mathbb C^n$ for a finite index set, and an operator on $A\otimes B\otimes C$ is a complex matrix indexed by $A\times(B\times C)$. Logarithms are binary (p. 1), so every quantity is in bits.
--
--   - **Von Neumann entropy** $S(\rho)=-\operatorname{Tr}\rho\log\rho$, with $0\log0=0$.
--   - **Relative entropy** $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, and $+\infty$ otherwise, an extended real.
--   - **Shannon entropy** $H(q)=-\sum_jq_j\log q_j$.
--   - **Isometry** $V:B\to\hat B$: $V^\dagger V=1$. **Embedding** of $\rho_{ABC}$ into $\hat A\hat B\hat C$: $(V_A\otimes V_B\otimes V_C)\rho(V_A\otimes V_B\otimes V_C)^\dagger$.
--   - **Pure state** $|\psi\rangle\langle\psi|$ of a unit vector $\psi$.
--   - **Marginals** $\rho_{AB},\rho_{BC},\rho_{AC},\rho_A,\rho_B,\rho_C$ by partial traces.
--   - **Conditional mutual information** $I(A:C|B)_\rho=S(AB)+S(BC)-S(B)-S(ABC)$ and **mutual information** $I(X:Y)=S(X)+S(Y)-S(XY)$.
--
--   **Formalization Note.** Logarithms of operators use the continuous functional calculus of $\log_2$ with $\log_2 0=0$, which is the convention $0\log0=0$ and makes $\log\sigma$ the logarithm on the support of $\sigma$. Traces are taken through their real part (they are real on Hermitian operators). The support condition is written $\ker\sigma\subseteq\ker\rho$.
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Section I, pp. 1-2 (entropies, D, I(A:C|B)); p. 5 (embeddings)

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

/-!
# Entropies, relative entropy and marginals in bits

Ibinson, Linden, Winter, *Robustness of quantum Markov chains*, arXiv:quant-ph/0611057v1,
Section I (pp. 1-2) and Section III (pp. 4-5).

Conventions. A finite-dimensional system is a finite index type; an operator on `A ⊗ B ⊗ C` is a
complex matrix indexed by `A × (B × C)` (Lean's `A × B × C`). "log" is the binary logarithm
throughout (PDF p. 1: "log in this paper is always the binary logarithm"), so every entropy is in
bits. A state is a density matrix (`QAlgorithms.IsDensityMatrix`: positive semidefinite, trace 1).
-/

noncomputable section

open scoped Matrix ComplexOrder Kronecker

namespace QMarkovRobust

/-- The von Neumann entropy in bits, `S(ρ) = −Tr ρ log ρ` (PDF p. 1), with `log = log₂` applied by
the continuous functional calculus; since `Real.logb 2 0 = 0` this is the convention `0 log 0 = 0`
on the kernel. Real part of the trace (the trace is real for Hermitian `ρ`). -/
def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -((ρ * cfc (Real.logb 2) ρ).trace.re)

/-- The quantum relative entropy in bits (PDF p. 2), `D(ρ‖σ) = Tr ρ (log ρ − log σ)` when
`supp ρ ⊆ supp σ` (written `ker σ ⊆ ker ρ`), and `+∞` otherwise. Valued in `EReal`. -/
def relEnt {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : EReal :=
  haveI := Classical.propDecidable
  if LinearMap.ker (Matrix.toLin' σ) ≤ LinearMap.ker (Matrix.toLin' ρ) then
    (((ρ * cfc (Real.logb 2) ρ).trace.re - (ρ * cfc (Real.logb 2) σ).trace.re : ℝ) : EReal)
  else ⊤

/-- The Shannon entropy in bits of a (probability) vector, `H(q) = −Σ q_j log q_j` (`0 log 0 = 0`). -/
def shannon {ι : Type} [Fintype ι] (q : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (q i) / Real.log 2

/-- `V : B → B̂` (a `B̂ × B` matrix) is an isometry, `V† V = 1`. -/
def IsIsometry {m n : Type} [Fintype m] [DecidableEq n] (V : Matrix m n ℂ) : Prop :=
  Vᴴ * V = 1

/-- The pure state `|ψ⟩⟨ψ|`. -/
def pureState {n : Type} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- `ψ` is a unit vector, `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec {n : Type} [Fintype n] (ψ : n → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The state `(V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†` of `Â B̂ Ĉ`, i.e. `ρ` regarded as a state of
the larger systems via the isometric embeddings `A ↪ Â`, `B ↪ B̂`, `C ↪ Ĉ` (PDF p. 5). -/
def embed {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C]
    (VA : Matrix A' A ℂ) (VB : Matrix B' B ℂ) (VC : Matrix C' C ℂ)
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A' × B' × C') (A' × B' × C') ℂ :=
  (VA ⊗ₖ (VB ⊗ₖ VC)) * ρ * (VA ⊗ₖ (VB ⊗ₖ VC))ᴴ

section marginals

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- `ρ_AB = Tr_C ρ_ABC`. -/
def margAB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  WildeQIT.partialTraceRight (ρ.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))

/-- `ρ_BC = Tr_A ρ_ABC`. -/
def margBC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  WildeQIT.partialTraceLeft ρ

/-- `ρ_AC = Tr_B ρ_ABC`. -/
def margAC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun x y => ∑ b, ρ (x.1, b, x.2) (y.1, b, y.2)

/-- `ρ_A = Tr_BC ρ_ABC`. -/
def margA (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix A A ℂ :=
  WildeQIT.partialTraceRight ρ

/-- `ρ_B = Tr_AC ρ_ABC`. -/
def margB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix B B ℂ :=
  WildeQIT.partialTraceRight (margBC ρ)

/-- `ρ_C = Tr_AB ρ_ABC`. -/
def margC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix C C ℂ :=
  WildeQIT.partialTraceLeft (margBC ρ)

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Quantum conditional mutual information in bits (PDF p. 1),
`I(A:C|B)_ρ = S(AB) + S(BC) − S(B) − S(ABC)`. -/
def cmi (ρ : Matrix (A × B × C) (A × B × C) ℂ) : ℝ :=
  vnEntropy (margAB ρ) + vnEntropy (margBC ρ) - vnEntropy (margB ρ) - vnEntropy ρ

end marginals

/-- Quantum mutual information in bits of a bipartite operator on `X ⊗ Y` (PDF p. 1),
`I(X:Y) = S(X) + S(Y) − S(XY)`. -/
def mutualInfo {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  vnEntropy (WildeQIT.partialTraceRight ρ) + vnEntropy (WildeQIT.partialTraceLeft ρ) - vnEntropy ρ

end QMarkovRobust


