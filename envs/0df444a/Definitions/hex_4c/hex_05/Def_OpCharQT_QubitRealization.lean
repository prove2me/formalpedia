-- Prove2me | Definitions.hex_4c.hex_05.Def_OpCharQT_QubitRealization
-- name    : OpCharQT_QubitRealization
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:52.868487+00:00
-- url     : https://prove2.me/theorems/4c05d9ec-93c4-5b6d-b432-1ee0054c5b6a
-- title:
--   Quantum realization of the qubit group generator experiment
-- statement:
--   The quantum realization uses two Bell pairs $|\Phi^+\rangle_{12}\otimes|\Phi^+\rangle_{34}$, $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$; Alice holds qubit 1, Bob qubit 4 and Erwin qubits 2 and 3.
--
--   1. Alice's and Bob's observables, in the main-text order, are $A_0=B_0=\sigma_x$, $A_1=B_1=\sigma_y$, $A_2=B_2=\sigma_z$, $A_3=B_3=\mathbb 1$.
--   2. Erwin, for setting $r\in\mathbb Z_3$, measures in the basis $\{(\sigma_\mu\xi_r^\dagger\otimes\mathbb 1)|\Phi^+\rangle\}_{\mu\in\mathbb Z_2^2}$ with $\sigma_{00}=\mathbb 1$, $\sigma_{01}=\sigma_x$, $\sigma_{10}=\sigma_y$, $\sigma_{11}=\sigma_z$, and $\xi_0=\mathbb 1$, $\xi_1=e^{i\theta\sigma_z/2}$, $\xi_2=e^{i\theta\sigma_x/2}$ (App. IX A).
--   3. For operators $X,Y$ on a qubit, the expectation value
--   $$\langle\Phi^+_{12}\Phi^+_{34}|\,X_1\otimes|\chi_{r,\mu}\rangle\langle\chi_{r,\mu}|_{23}\otimes Y_4\,|\Phi^+_{12}\Phi^+_{34}\rangle$$
--   with $\chi_{r,\mu}$ Erwin's measurement vector. For $X=A_\nu$, $Y=B_\alpha$ it is the probability of the outcome $\mu$ times the conditional correlation $\langle A_\nu B_\alpha\rangle_{r,\mu}$.
--
--   This realization defines the target correlations of the experiment and shows that Condition 1 can be met.
--
--   **Formalization Note** $e^{i\theta\sigma/2}$ is written as $\cos(\theta/2)\mathbb 1+i\sin(\theta/2)\sigma$ (valid since $\sigma^2=\mathbb 1$); the expectation is an explicit sum over computational-basis indices.
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Sec. II A, p. 3; App. IX A, pp. 16-17

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic

set_option autoImplicit false

/-!
# The quantum realization of the qubit group generator experiment

arXiv:2610.03694v2, Sec. II A (p. 3) and App. IX A (pp. 16–17).

Two Bell pairs `|Φ⁺⟩₁₂ ⊗ |Φ⁺⟩₃₄`; Alice holds qubit 1, Bob qubit 4, Erwin qubits 2, 3.
Alice's and Bob's observables in the main-text order `A₀ = σx, A₁ = σy, A₂ = σz, A₃ = 1`.
Erwin's setting `r` measures in the basis `{(σ_μ ξ_r† ⊗ 1)|Φ⁺⟩}_μ` with `σ₀₀ = 1, σ₀₁ = σx,
σ₁₀ = σy, σ₁₁ = σz` and `ξ₀ = 1, ξ₁ = e^{iθσz/2}, ξ₂ = e^{iθσx/2}` (App. IX A).
-/

noncomputable section

namespace OpCharQT

open Matrix Complex

/-- Pauli `σx`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `σy`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
/-- Pauli `σz`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `σ_μ` for `μ ∈ ℤ₂²`: `σ₀₀ = 1, σ₀₁ = σx, σ₁₀ = σy, σ₁₁ = σz` (p. 3). -/
def sigmaMu (μ : Z22) : Matrix (Fin 2) (Fin 2) ℂ :=
  if μ = (0, 0) then 1 else if μ = (0, 1) then sigmaX else if μ = (1, 0) then sigmaY else sigmaZ

/-- Alice's (= Bob's) observables in the main-text order: `σx, σy, σz, 1` (p. 3). -/
def qubitObs (ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := ![sigmaX, sigmaY, sigmaZ, 1] ν

/-- `ξ₀ = 1`, `ξ₁ = e^{iθσz/2} = cos(θ/2)·1 + i sin(θ/2)·σz`,
`ξ₂ = e^{iθσx/2} = cos(θ/2)·1 + i sin(θ/2)·σx` (App. IX A, p. 16). -/
def xi (θ : ℝ) (r : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, (Real.cos (θ / 2) : ℂ) • 1 + (I * Real.sin (θ / 2)) • sigmaZ,
    (Real.cos (θ / 2) : ℂ) • 1 + (I * Real.sin (θ / 2)) • sigmaX] r

/-- The Bell vector `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` as a function of the two qubit indices. -/
def bell (i j : Fin 2) : ℂ := if i = j then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- Erwin's measurement vector `(σ_μ ξ_r† ⊗ 1)|Φ⁺⟩` on qubits 2, 3. -/
def erwinVec (θ : ℝ) (r : Fin 3) (μ : Z22) (b c : Fin 2) : ℂ :=
  ∑ b' : Fin 2, (sigmaMu μ * (xi θ r)ᴴ) b b' * bell b' c

/-- The expectation value `⟨Φ⁺₁₂ Φ⁺₃₄| X₁ ⊗ |χ⟩⟨χ|₂₃ ⊗ Y₄ |Φ⁺₁₂ Φ⁺₃₄⟩`, where `χ` is Erwin's
measurement vector for setting `r`, outcome `μ`. For `X = A_ν`, `Y = B_α` this is the
probability of outcome `μ` times the conditional correlation `⟨A_ν B_α⟩_{r,μ}`. -/
def qubitExpect (θ : ℝ) (r : Fin 3) (μ : Z22) (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
  ∑ a' : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2, ∑ d' : Fin 2,
    star (bell a b * bell c d) * X a a' * (erwinVec θ r μ b c * star (erwinVec θ r μ b' c'))
      * Y d d' * (bell a' b' * bell c' d')

end OpCharQT


