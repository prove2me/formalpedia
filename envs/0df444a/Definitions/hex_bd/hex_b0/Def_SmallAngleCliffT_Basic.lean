-- Prove2me | Definitions.hex_bd.hex_b0.Def_SmallAngleCliffT_Basic
-- name    : SmallAngleCliffT_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:20.802576+00:00
-- url     : https://prove2.me/theorems/bdb0ebeb-8053-50ee-88d5-c4acd21594f2
-- title:
--   Pauli matrices, $S$, the rotation channel $\mathcal Z_\theta(\rho)=e^{i\theta Z}\rho e^{-i\theta Z}$ and the S–Z twirl $\mathcal T_U$
-- statement:
--   Let $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}$, $Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$ be the Pauli matrices, $S=\mathrm{diag}(1,i)$ and $S^\dagger=\mathrm{diag}(1,-i)$.
--
--   1. The rotation gate is $R_Z(\theta)=e^{i\theta Z}=\mathrm{diag}(e^{i\theta},e^{-i\theta})$ (Eq. (1): no factor $1/2$, positive sign), and its channel is $\mathcal Z_\theta(\rho)=e^{i\theta Z}\rho\,e^{-i\theta Z}$ on $2\times2$ complex matrices $\rho$.
--   2. For $U\in SU(2)$ (a $2\times2$ unitary of determinant $1$, Eq. (22): $U=\begin{pmatrix}u&-v^*\\v&u^*\end{pmatrix}$), the twirl is (Eq. (23))
--   $$\mathcal T_U(\rho)=\frac14\sum_{V\in\{I,S,S^\dagger,Z\}}(VUV^\dagger)\,\rho\,(VU^\dagger V^\dagger).$$
--
--   These are the target rotation channel and the twirled unitaries from which the paper builds its linear combinations of channels.
--
--   **Formalization Note** $e^{i\theta Z}$ is written as the diagonal matrix $\mathrm{diag}(e^{i\theta},e^{-i\theta})$, which it equals since $Z=\mathrm{diag}(1,-1)$. Channels are functions on all $2\times2$ complex matrices (they are linear). $U$ ranges over Mathlib's `Matrix.specialUnitaryGroup (Fin 2) ℂ`.
-- source:
--   Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Eq. (1), p. 4; Section IV A, p. 8; Eqs. (22)-(23), p. 9

import Mathlib

set_option autoImplicit false

/-!
# Pauli matrices, the phase gate, the rotation channel `Z_θ` and the S–Z twirl `T_U`

Bothe, Sünderhauf, Witham, Campbell, Blunt, *More efficient Clifford+T synthesis for small-angle
rotations and application to Trotterization*, arXiv:2605.31544v2, Eq. (1) (p. 4), Section IV A
(p. 8), Eqs. (22)–(23) (p. 9).

Conventions of the paper: `R_Z(θ) = e^{iθZ}` (no factor `1/2`, positive sign), and the channel
`Z_θ(ρ) = e^{iθZ} ρ e^{−iθZ}`. Since `Z = diag(1, −1)`, `e^{iθZ} = diag(e^{iθ}, e^{−iθ})`, which is
how it is written below. Channels act on all `2 × 2` complex matrices (they are linear maps).
-/

noncomputable section

namespace SmallAngleCliffT

open Matrix

/-- The Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `Z = diag(1, −1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The phase gate `S = diag(1, i)`. -/
def gateS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- `S† = diag(1, −i)`. -/
def gateSdag : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]

/-- The rotation gate `R_Z(θ) = e^{iθZ} = diag(e^{iθ}, e^{−iθ})` (Eq. (1), p. 4). -/
def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((θ : ℂ) * Complex.I), 0; 0, Complex.exp (-((θ : ℂ) * Complex.I))]

/-- The rotation channel `Z_θ(ρ) = e^{iθZ} ρ e^{−iθZ}` (p. 8), on every `2 × 2` complex matrix. -/
def rotChannel (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotZ θ * ρ * (rotZ θ)ᴴ

/-- The twirling set `{I, S, S†, Z}` of Eq. (23), as a list of matrices. -/
def twirlSet : List (Matrix (Fin 2) (Fin 2) ℂ) := [1, gateS, gateSdag, pauliZ]

/-- The S–Z twirl of an `SU(2)` unitary `U` (Eq. (23), p. 9):
`T_U(ρ) = (1/4) Σ_{V ∈ {I, S, S†, Z}} (V U V†) ρ (V U† V†)`. -/
def twirl (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • (twirlSet.map fun V =>
    (V * (U : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ) * ρ *
      (V * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Vᴴ)).sum

end SmallAngleCliffT


