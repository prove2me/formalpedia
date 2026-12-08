-- Prove2me | Definitions.hex_5f.hex_a5.Def_ApproxHolevo_QubitChannels
-- name    : ApproxHolevo_QubitChannels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:02.381072+00:00
-- url     : https://prove2.me/theorems/5fa57396-e3c3-5ba7-bccf-2e6eeb541f02
-- title:
--   Amplitude damping $\mathcal A_p$ (Eq. (28)), qubit depolarizing $\mathcal D_p$ and $\mathcal N_p=p\mathcal A_p+(1-p)\mathcal D_p$ (Eq. (32))
-- statement:
--   - $\mathcal A_p(\rho)=K_1\rho K_1^\dagger+K_2\rho K_2^\dagger$ with $K_1=|0\rangle\langle0|+\sqrt{1-p}|1\rangle\langle1|$, $K_2=\sqrt p|0\rangle\langle1|$, $p\in[0,1]$ (Eq. (28)).
--   - $\mathcal D_p(\rho)=(1-p)\rho+\frac p3(X\rho X+Y\rho Y+Z\rho Z)$ (p. 14).
--   - $\mathcal N_p=p\mathcal A_p+(1-p)\mathcal D_p$ for $p\in[0,1]$ (Eq. (32)).
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Eq. (28), p. 13; Eq. (32), p. 14

import Mathlib
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

/-!
# Amplitude damping, qubit depolarizing and the mixture `N_p`

arXiv:1709.01111v3: Eq. (28) (p. 13) and Eq. (32) (p. 14).
-/

noncomputable section

namespace ApproxHolevo

open Matrix
open scoped ComplexOrder

/-- The amplitude damping channel `A_p(ρ) = K₁ρK₁† + K₂ρK₂†` (Eq. (28)),
`K₁ = |0⟩⟨0| + √(1−p)|1⟩⟨1|`, `K₂ = √p|0⟩⟨1|`, `p ∈ [0, 1]`. -/
def ampDamp (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt (1 - p) : ℂ)]
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt p : ℂ); 0, 0]
  K₁ * ρ * K₁ᴴ + K₂ * ρ * K₂ᴴ

/-- The qubit depolarizing channel `D_p(ρ) = (1 − p)ρ + (p/3)(XρX + YρY + ZρZ)` (p. 14). -/
def depol3 (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) • (pauli 1 * ρ * pauli 1 + pauli 2 * ρ * pauli 2 + pauli 3 * ρ * pauli 3)

/-- The channel `N_p = p A_p + (1 − p) D_p` (Eq. (32)), `p ∈ [0, 1]`. -/
def chanNp (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p : ℂ) • ampDamp p ρ + ((1 - p : ℝ) : ℂ) • depol3 p ρ

end ApproxHolevo


