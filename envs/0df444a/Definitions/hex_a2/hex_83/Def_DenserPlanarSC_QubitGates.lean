-- Prove2me | Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates
-- name    : DenserPlanarSC_QubitGates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:22.695056+00:00
-- url     : https://prove2.me/theorems/a2838443-8b58-5113-95bc-a21123c0f87e
-- title:
--   Qubit registers, operators and the single-qubit gates $I,X,Y,Z,H,S,T$ and $e^{i\theta Z}$
-- statement:
--   A register of $k$ qubits has the computational basis of bit strings $\{0,1\}^k$ (qubit $q$ is coordinate $q$; $0\mapsto|0\rangle$, $1\mapsto|1\rangle$), and operators on it are complex $2^k\times 2^k$ matrices indexed by these strings. $|0\cdots0\rangle$ is the all-zero string.
--
--   The single-qubit gates are the Paulis $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Y=\begin{pmatrix}0&-i\\ i&0\end{pmatrix}$, $Z=\mathrm{diag}(1,-1)$, the Hadamard $H=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$, $S=\mathrm{diag}(1,i)$, $T=\mathrm{diag}(1,e^{i\pi/4})$ (p. 41), and the rotation $e^{i\theta Z}=\mathrm{diag}(e^{i\theta},e^{-i\theta})$ used by the multiplexed rotations of Definitions 4 and 6.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Section V C, pp. 40-41; Appendix E 1, p. 87

import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace DenserPlanarSC

/-!
# Qubits, computational bases and single-qubit gates

Low, Huggins, Berry, Khattar, White, Rubin, Babbush, *A Denser Planar Surface Code*,
arXiv:2605.30455v1, Sections IV C and V C (pp. 32-33, 40-41, 45) and Appendix E 1 (p. 87).

* A qubit's computational basis is `Bool` (`false = |0⟩`, `true = |1⟩`); a register of `k`
  qubits has basis `QBasis k = Fin k → Bool` (qubit `q` of the register is coordinate `q`).
* `Op k` is the algebra of complex `2^k × 2^k` matrices indexed by that basis.
* The single-qubit gates `I, X, Y, Z, H, S, T` as printed on p. 41:
  `T = diag(1, e^{iπ/4})`, `S = diag(1, i)`, `H = (1/√2)[[1,1],[1,-1]]`.
* `rotZ θ = exp(iθZ) = diag(e^{iθ}, e^{-iθ})`, the rotation of Definition 4 (eq. (5.6), p. 40).
-/

/-- Computational basis of a register of `k` qubits: one bit per qubit. -/
abbrev QBasis (k : ℕ) := Fin k → Bool

/-- Operators on a register of `k` qubits. -/
abbrev Op (k : ℕ) := Matrix (QBasis k) (QBasis k) ℂ

/-- The all-zero basis string `|0…0⟩` of a register. -/
def zeroString (k : ℕ) : QBasis k := fun _ => false

/-- Single-qubit identity. -/
def gateI : Matrix Bool Bool ℂ := 1

/-- Pauli `X`. -/
def gateX : Matrix Bool Bool ℂ := Matrix.of fun i j => if i = j then 0 else 1

/-- Pauli `Y = [[0, -i], [i, 0]]`. -/
def gateY : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j then 0 else if i = false then -Complex.I else Complex.I

/-- Pauli `Z = diag(1, -1)`. -/
def gateZ : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j then (if i = false then 1 else -1) else 0

/-- Hadamard `H = (1/√2)[[1, 1], [1, -1]]`. -/
def gateH : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => ((Real.sqrt 2)⁻¹ : ℂ) * (if i = true ∧ j = true then -1 else 1)

/-- Phase gate `S = diag(1, i)`. -/
def gateS : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j then (if i = false then 1 else Complex.I) else 0

/-- `T = diag(1, e^{iπ/4})`. -/
def gateT : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    if i = j then (if i = false then 1 else Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) else 0

/-- `exp(iθZ) = diag(e^{iθ}, e^{-iθ})` (the rotation applied by Definitions 4 and 6). -/
def rotZ (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    if i = j then (if i = false then Complex.exp (Complex.I * θ) else Complex.exp (-(Complex.I * θ)))
    else 0

end DenserPlanarSC


