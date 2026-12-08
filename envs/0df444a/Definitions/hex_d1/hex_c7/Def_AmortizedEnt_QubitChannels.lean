-- Prove2me | Definitions.hex_d1.hex_c7.Def_AmortizedEnt_QubitChannels
-- name    : AmortizedEnt_QubitChannels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:36.338823+00:00
-- url     : https://prove2.me/theorems/d1c7a231-2de1-5097-a614-cec30f71f288
-- title:
--   The qubit channels $\mathcal A_p$, $\mathcal D_p$, $\mathcal N_p$, $\overline{\mathcal N}_p$ of Section 6
-- statement:
--   In the standard qubit basis with Pauli operators $X,Y,Z$: the amplitude damping channel $\mathcal A_p(\rho)=K_1\rho K_1^\dagger+K_2\rho K_2^\dagger$, $K_1=|0\rangle\langle0|+\sqrt{1-p}|1\rangle\langle1|$, $K_2=\sqrt p|0\rangle\langle1|$ (6.2)–(6.4); the depolarizing channel $\mathcal D_p(\rho)=(1-p)\rho+\frac p3(X\rho X+Y\rho Y+Z\rho Z)$ (6.5); $\mathcal N_p=p\mathcal A_p+(1-p)\mathcal D_p$ (6.1); and $\overline{\mathcal N}_p(\rho)=\frac12[\mathcal N_p(\rho)+X\mathcal N_p(X\rho X)X]$ (6.6). They are maps of $2\times2$ matrices; the statements take channels agreeing with them.
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, pp. 21–22, Eqs. (6.1)–(6.6)

import Mathlib

open Matrix

noncomputable section

namespace AmortizedEnt

/-!
# The qubit channels `A_p`, `D_p`, `N_p`, `N̄_p` of Section 6

Kaur–Wilde, arXiv:1707.07721v3, Eqs. (6.1)–(6.6), pp. 21–22. Qubit operators are `Fin 2`-indexed
matrices in the standard basis `|0⟩, |1⟩`.
-/

/-- Pauli `X = |0⟩⟨1| + |1⟩⟨0|`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y = −i|0⟩⟨1| + i|1⟩⟨0|`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z = |0⟩⟨0| − |1⟩⟨1|`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Amplitude damping channel (Eqs. (6.2)–(6.4)): `A_p(ρ) = K₁ρK₁† + K₂ρK₂†`,
`K₁ = |0⟩⟨0| + √(1−p)|1⟩⟨1|`, `K₂ = √p|0⟩⟨1|`. -/
def ampDampMap (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt (1 - p) : ℂ)]
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt p : ℂ); 0, 0]
  K₁ * ρ * K₁ᴴ + K₂ * ρ * K₂ᴴ

/-- Qubit depolarizing channel (Eq. (6.5)): `D_p(ρ) = (1 − p)ρ + (p/3)(XρX + YρY + ZρZ)`. -/
def depolMap (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ)

/-- The channel `N_p(ρ) = p A_p(ρ) + (1 − p) D_p(ρ)` (Eq. (6.1)); the letter `p` is both the
mixing weight and the noise parameter, as printed. -/
def npMap (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p : ℂ) • ampDampMap p ρ + ((1 - p : ℝ) : ℂ) • depolMap p ρ

/-- The channel `N̄_p(ρ) = ½[N_p(ρ) + X N_p(XρX) X]` (Eq. (6.6)). -/
def nbarMap (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (npMap p ρ + pauliX * npMap p (pauliX * ρ * pauliX) * pauliX)

example : depolMap 0 1 = 1 := by simp [depolMap]

end AmortizedEnt


