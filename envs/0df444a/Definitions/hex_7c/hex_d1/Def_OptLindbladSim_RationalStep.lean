-- Prove2me | Definitions.hex_7c.hex_d1.Def_OptLindbladSim_RationalStep
-- name    : OptLindbladSim_RationalStep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:06.278218+00:00
-- url     : https://prove2.me/theorems/7cd171ff-f127-55d4-8249-cddd519a0542
-- title:
--   The rational CPTP step: K, R_δ, N_δ, J_δ, W_δ and Φ_δ ((22)-(24))
-- statement:
--   For Hermitian $H$, jump operators $L_1,\dots,L_m$ and $\delta\ge0$: $K=iH+\tfrac12B^\dagger B$, $R_\delta=(I+\delta K/2)^{-1}$ (22), $N_\delta=(I-\delta K/2)R_\delta$, $J_\delta=\sqrt\delta\,BR_\delta$ (23), $W_\delta\psi=|0\rangle_E\otimes N_\delta\psi+J_\delta\psi$, and $\Phi_\delta(\rho)=\operatorname{Tr}_E(W_\delta\rho W_\delta^\dagger)$ (24).
--
--   **Formalization Note** $R_\delta$ is the matrix inverse; $I+\delta K/2$ is invertible for $\delta\ge0$ (proof of Lemma 2.1).
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Section 2, (22)-(24), pp. 10-11

import Definitions.hex_a8.hex_21.Def_OptLindbladSim_Model

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Section 2, (22)-(24), pp. 10-11: the rational CPTP step.
`K = iH + ½B†B`, `R_δ = (I + δK/2)^{-1}`, `N_δ = (I − δK/2)R_δ`, `J_δ = √δ B R_δ`,
`W_δψ = |0⟩_E ⊗ N_δψ + J_δψ` and `Φ_δ(ρ) = Tr_E(W_δ ρ W_δ†)`.

**Formalization Note** `R_δ` is Mathlib's matrix inverse; for `δ ≥ 0` and Hermitian `H` the matrix
`I + δK/2` is invertible (Lemma 2.1's proof), so no junk value is used in that range.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- `K = iH + ½ B†B` (22). -/
def Kop (H : Op ι) (L : Fin m → Op ι) : Op ι :=
  Complex.I • H + (1 / 2 : ℂ) • ((stackB L)ᴴ * stackB L)

/-- `R_δ = (I + δK/2)^{-1}` (22). -/
def Rdel (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) : Op ι :=
  (1 + ((δ / 2 : ℝ) : ℂ) • Kop H L)⁻¹

/-- `N_δ = (I − δK/2) R_δ` (23). -/
def Ndel (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) : Op ι :=
  (1 - ((δ / 2 : ℝ) : ℂ) • Kop H L) * Rdel δ H L

/-- `J_δ = √δ B R_δ : H_S → H_E ⊗ H_S` (23). -/
def Jdel (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) : Matrix (Lab m × ι) ι ℂ :=
  ((Real.sqrt δ : ℝ) : ℂ) • (stackB L * Rdel δ H L)

/-- `W_δ ψ = |0⟩_E ⊗ N_δ ψ + J_δ ψ` (Lemma 2.1). -/
def Wdel (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) : Matrix (Lab m × ι) ι ℂ :=
  fun x y => (if x.1 = 0 then Ndel δ H L x.2 y else 0) + Jdel δ H L x y

/-- `Φ_δ(ρ) = Tr_E(W_δ ρ W_δ†)` (24). -/
def Phi (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (ρ : Op ι) : Op ι :=
  traceE (Wdel δ H L * ρ * (Wdel δ H L)ᴴ)

end OptLindbladSim


