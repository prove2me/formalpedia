-- Prove2me | Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
-- name    : PlanckThermal_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:43.478055+00:00
-- url     : https://prove2.me/theorems/fae7fe8d-24be-52f9-80d2-d2c70efe631b
-- title:
--   Density matrices, Bures angle $D_A$ and distance $D_B$, spectral seminorm, Gibbs state $\omega(\beta,H)$
-- statement:
--   Let $S$ have Hilbert space $\mathbb C^d$. A **density matrix** is a positive semidefinite $d\times d$ matrix of trace one. With the fidelity $F(\rho,\sigma)=\big(\mathrm{Tr}\sqrt{\sqrt\sigma\,\rho\,\sqrt\sigma}\big)^2$ (A.1), the **Bures angle** and **Bures distance** are
--
--   $$
--   D_A(\rho,\sigma)=\arccos\sqrt{F(\rho,\sigma)},\qquad D_B(\rho,\sigma)=\sqrt{2\big(1-\sqrt{F(\rho,\sigma)}\big)}\qquad\text{(A.2), (A.3)}.
--   $$
--
--   The **spectral seminorm** of a Hermitian operator is $\|A\|=\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14); it vanishes on multiples of the identity. The **Gibbs state** at inverse temperature $\beta$ is $\omega(\beta,H)=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$ (C.1).
--
--   These are the distance, seminorm and thermal states in which every statement of the mission is written; $D=D_A$ throughout, as in the paper.
--
--   **Formalization Note** The fidelity is the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$, equal to (A.1) on positive semidefinite matrices. $\lambda_{\max}$ and $\lambda_{\min}$ are the supremum and infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors (the extreme eigenvalues for Hermitian $A$; on a zero-dimensional space the value is $0$). The matrix exponential is Mathlib's `NormedSpace.exp`.
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Supplemental Material A, Eqs. (A.1)–(A.3), (A.14); Eq. (C.1), p. SM 1–2, SM 5 (PDF p. 8–9, 12)

import Mathlib
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-!
# States, Bures angle and distance, spectral seminorm, Gibbs states

Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, *An information-theoretic proof of the
Planckian bound for thermalization*, arXiv:2506.19188v1, Supplemental Material A, Eqs. (A.1)–(A.3),
(A.14), p. SM 1–2, and Eq. (C.1), p. SM 5.

* A **density matrix** on a finite-dimensional space is a positive semidefinite matrix of trace 1.
* The fidelity `F(ρ, σ) = (Tr √(√σ ρ √σ))²` (A.1) is the published `WildeQIT.fidelity`
  (`‖√ρ √σ‖₁²`, equal to (A.1) for positive semidefinite `ρ, σ`).
* **Bures angle** `D_A(ρ, σ) = arccos √F(ρ, σ)` (A.2); **Bures distance**
  `D_B(ρ, σ) = √(2(1 − √F(ρ, σ)))` (A.3).
* **Spectral seminorm** `‖A‖ = λ_max(A) − λ_min(A)` (A.14), with `λ_max`, `λ_min` the supremum and
  infimum of the Rayleigh quotient `⟨v, A v⟩` over unit vectors (the largest and smallest
  eigenvalue for Hermitian `A`).
* **Gibbs state** `ω(β, H) = e^{−βH} / Tr e^{−βH}` (C.1).
-/

variable {d : Type} [Fintype d] [DecidableEq d]

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Bures angle `D_A(ρ, σ) = arccos √F(ρ, σ)` (Eq. (A.2)); the paper's `D`. -/
noncomputable def buresAngle (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.arccos (Real.sqrt (WildeQIT.fidelity ρ σ))

/-- Bures distance `D_B(ρ, σ) = √(2(1 − √F(ρ, σ)))` (Eq. (A.3)). -/
noncomputable def buresDist (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.sqrt (2 * (1 - Real.sqrt (WildeQIT.fidelity ρ σ)))

/-- The set of Rayleigh quotients `Re ⟨v, A v⟩` over unit vectors `v`. -/
def rayleighSet (A : Matrix d d ℂ) : Set ℝ :=
  {r | ∃ v : d → ℂ, star v ⬝ᵥ v = 1 ∧ r = (star v ⬝ᵥ (A *ᵥ v)).re}

/-- `λ_max(A)`: the largest eigenvalue of a Hermitian `A` (supremum of the Rayleigh quotient). -/
noncomputable def lamMax (A : Matrix d d ℂ) : ℝ := sSup (rayleighSet A)

/-- `λ_min(A)`: the smallest eigenvalue of a Hermitian `A` (infimum of the Rayleigh quotient). -/
noncomputable def lamMin (A : Matrix d d ℂ) : ℝ := sInf (rayleighSet A)

/-- Spectral seminorm `‖A‖ = λ_max(A) − λ_min(A)` (Eq. (A.14)). -/
noncomputable def specSeminorm (A : Matrix d d ℂ) : ℝ := lamMax A - lamMin A

/-- Gibbs state `ω(β, H) = e^{−βH} / Tr e^{−βH}` (Eq. (C.1)). -/
noncomputable def gibbs (β : ℝ) (H : Matrix d d ℂ) : Matrix d d ℂ :=
  (Matrix.trace (NormedSpace.exp (-((β : ℂ) • H))))⁻¹ • NormedSpace.exp (-((β : ℂ) • H))

end PlanckThermal


