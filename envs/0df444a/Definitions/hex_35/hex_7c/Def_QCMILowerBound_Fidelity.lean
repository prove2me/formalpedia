-- Prove2me | Definitions.hex_35.hex_7c.Def_QCMILowerBound_Fidelity
-- name    : QCMILowerBound_Fidelity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:26.727947+00:00
-- url     : https://prove2.me/theorems/357cf7bc-9a50-5f23-adc3-5837bb143876
-- title:
--   Root fidelity $F(\rho,\sigma)=\operatorname{Tr}|\sqrt\rho\sqrt\sigma|$, sorted eigenvalue vectors $\lambda^\downarrow,\lambda^\uparrow$ and $H(p\|q)$
-- statement:
--   For matrices $\rho,\sigma$: the root fidelity $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1=\operatorname{Tr}|\sqrt\rho\sqrt\sigma|$ (the fidelity of [25], with $F(\rho,\rho)=1$). For a Hermitian matrix $\rho$ on $\mathbb C^n$, $\lambda^\downarrow(\rho)$ lists its eigenvalues in decreasing order and $\lambda^\uparrow(\rho)$ in increasing order, $\lambda^\uparrow_j=\lambda^\downarrow_{n-1-j}$. For vectors $p,q$, $H(p\|q)=\sum_jp_j\log(p_j/q_j)$ (natural logarithm). (Remark 3.3, p. 9.)
--
--   **Formalization Note** $\lambda^\downarrow$ is the published `MomentPolytopes.QuantumFunctionals.spec`; the mission applies these objects only to positive definite density matrices, where every eigenvalue is positive.
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Remark 3.3 (p. 9)

import Mathlib
import Definitions.hex_93.hex_bf.Def_QCMILowerBound_MatrixFunctions
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra

open scoped Matrix

noncomputable section

namespace QCMILowerBound

/-!
# Root fidelity, sorted eigenvalue vectors and the classical relative entropy (Remark 3.3)

L. Zhang, J. Wu, arXiv:1403.1424v2, Remark 3.3 (p. 9). `F(ρ, σ) = Tr|√ρ √σ|` is the fidelity of
[25] (root fidelity, `F(ρ, ρ) = 1`); `λ↓(ρ)` (`λ↑(ρ)`) lists the eigenvalues of `ρ` in decreasing
(increasing) order; `H(p‖q) = Σ_j p_j log(p_j / q_j)` (natural logarithm).
-/

/-- Root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁ = Tr|√ρ √σ|` (published `WildeQIT.traceNorm`). -/
def rootFidelity {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  WildeQIT.traceNorm (msqrt ρ * msqrt σ)

/-- `λ↓(ρ)`: the eigenvalues of a Hermitian `ρ` on `ℂ^m` in decreasing order, `λ↓_0 ≥ λ↓_1 ≥ ⋯`
(published `MomentPolytopes.QuantumFunctionals.spec`). -/
def eigDesc {m : ℕ} (ρ : Matrix (Fin m) (Fin m) ℂ) : Fin m → ℝ :=
  MomentPolytopes.QuantumFunctionals.spec ρ

/-- `λ↑(ρ)`: the eigenvalues of a Hermitian `ρ` on `ℂ^m` in increasing order,
`λ↑_j = λ↓_{m-1-j}`. -/
def eigAsc {m : ℕ} (ρ : Matrix (Fin m) (Fin m) ℂ) : Fin m → ℝ :=
  fun j => MomentPolytopes.QuantumFunctionals.spec ρ (Fin.rev j)

/-- The relative entropy of probability vectors `H(p‖q) = Σ_j p_j log(p_j / q_j)` (natural
logarithm); the mission applies it only to vectors with positive entries. -/
def klDiv {m : ℕ} (p q : Fin m → ℝ) : ℝ := ∑ j, p j * Real.log (p j / q j)

end QCMILowerBound


