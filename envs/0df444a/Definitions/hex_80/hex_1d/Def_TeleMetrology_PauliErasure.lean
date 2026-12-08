-- Prove2me | Definitions.hex_80.hex_1d.Def_TeleMetrology_PauliErasure
-- name    : TeleMetrology_PauliErasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:47.011987+00:00
-- url     : https://prove2.me/theorems/801d3a56-e732-52bb-be6c-87500cf17b1a
-- title:
--   Qubit depolarizing and dephasing channels, qudit erasure channel
-- statement:
--   * Pauli matrices $X,Y,Z$.
--   * Qubit **depolarizing** channel $\rho\mapsto(1-p)\rho+\tfrac p3(X\rho X+Y\rho Y+Z\rho Z)$ (Pauli channel (63) with $\mathbf p=\{1-p,p/3,p/3,p/3\}$).
--   * Qubit **dephasing** channel $\rho\mapsto(1-p)\rho+pZ\rho Z$ ($\mathbf p=\{1-p,0,0,p\}$).
--   * Qudit **erasure** channel $\mathbb C^d\to\mathbb C^{d+1}$, $\rho\mapsto(1-p)\rho+p\operatorname{Tr}(\rho)|e\rangle\langle e|$ (Eq. (70)), where $\mathbb C^d$ is spanned by the first $d$ basis vectors and the erasure state $|e\rangle$ is the last one.
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, p. 3; Eqs. (63)-(71), pp. 12-13

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite

/-!
# Depolarizing, dephasing and erasure channels

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3,
main text p. 3 (Eq. (8)); Sec. IV, Eqs. (63)–(73), pp. 12–13.

* Qubit Pauli matrices `X`, `Y`, `Z`.
* `depolarizing p ρ = (1 − p)ρ + (p/3)(XρX + YρY + ZρZ)`: the qubit Pauli channel (63) with
  `p = {1 − p, p/3, p/3, p/3}` (p. 13).
* `dephasing p ρ = (1 − p)ρ + p ZρZ`: `p = {1 − p, 0, 0, p}` (p. 13).
* `erasure d p ρ = (1 − p)ρ + p Tr(ρ) |e⟩⟨e|` (Eq. (70)): a qudit `ℂ^d` is embedded in
  `ℂ^{d+1}` (basis states `0, …, d − 1`) and the erasure state `|e⟩` is the extra basis state
  `d` (`Fin.last d`), orthogonal to the qudit; `p` is the erasure probability (`π` in (70)).
-/

noncomputable section

namespace TeleMetrology

open Matrix

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Qubit **depolarizing channel** with probability `p`. -/
def depolarizing (p : ℝ) : Chan (Fin 2) (Fin 2) :=
  fun ρ => ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ)

/-- Qubit **dephasing channel** with probability `p`. -/
def dephasing (p : ℝ) : Chan (Fin 2) (Fin 2) :=
  fun ρ => ((1 - p : ℝ) : ℂ) • ρ + ((p : ℝ) : ℂ) • (pauliZ * ρ * pauliZ)

/-- Embedding of operators on `ℂ^d` into operators on `ℂ^{d+1}` (the first `d` basis states). -/
def embedErasure (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun i j => if h : (i : ℕ) < d ∧ (j : ℕ) < d then ρ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Qudit **erasure channel** `ρ ↦ (1 − p)ρ + p Tr(ρ) |e⟩⟨e|` into `ℂ^{d+1}` (Eq. (70)). -/
def erasure (d : ℕ) (p : ℝ) : Chan (Fin d) (Fin (d + 1)) :=
  fun ρ => ((1 - p : ℝ) : ℂ) • embedErasure d ρ +
    ((p : ℝ) : ℂ) • (ρ.trace • Matrix.single (Fin.last d) (Fin.last d) 1)

end TeleMetrology


