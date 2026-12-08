-- Prove2me | Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient
-- name    : DenserPlanarSC_PhaseGradient
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:27.445127+00:00
-- url     : https://prove2.me/theorems/37f2da7c-80c2-50d4-a49c-b9d6e920027e
-- title:
--   Phase-gradient state $|\mathcal F_b\rangle$, quantum-quantum adders, CNOT fans and controlled adders
-- statement:
--   A $b$-qubit register holding $j\in[0,2^b)$ in binary has basis $\{0,\dots,2^b-1\}$.
--
--   - The **phase-gradient (Fourier resource) state** is $|\mathcal F_b\rangle=2^{-b/2}\sum_{j=0}^{2^b-1}e^{-2\pi ij/2^b}|j\rangle$ (Lemma 4).
--   - A **$b$-bit quantum-quantum adder** on registers $(a,\mathcal F)$ is any matrix $A$ with $A|x\rangle_a|j\rangle_{\mathcal F}=|x\rangle_a|(j+x)\bmod 2^b\rangle_{\mathcal F}$ for all $x,j\in[0,2^b)$.
--   - $\bigotimes_{j<b}\mathrm{CNOT}_{c,\mathcal F_j}$ flips every bit of $\mathcal F$ when qubit $c$ is $1$; on the value this is $j\mapsto 2^b-1-j$.
--   - The **controlled adder** is $|0\rangle\langle0|_{\rm ctrl}\otimes I+|1\rangle\langle1|_{\rm ctrl}\otimes A$.
--   - The kicked-back phase is $e^{i2\pi x/2^b}$ and the rotation angle of Lemmas 5 and 6 is $\theta_x=2\pi x/2^b$.
--   - For a vector $v$ on the address register and the target qubit(s), "$v$ with $|\mathcal F_b\rangle$" inserts the phase-gradient register in the state $|\mathcal F_b\rangle$ as a middle tensor factor.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Appendix E 1, Lemmas 4-6, p. 87

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace DenserPlanarSC

/-!
# Phase-gradient state, quantum-quantum adders and the CNOT fan (Lemmas 4-6)

arXiv:2605.30455v1, Appendix E 1, Lemmas 4-6, eqs. (E3)-(E7), p. 87.

A `b`-qubit register holding the integer `j ∈ [0, 2^b)` in binary has basis `Fin (2^b)`
(the value `j` stands for the basis string of its `b` binary digits).

* `fourierState b = |F_b⟩ = 2^{-b/2} Σ_{j<2^b} e^{-2πij/2^b} |j⟩` (Lemma 4).
* A `b`-bit quantum-quantum adder is any matrix `A` on two `b`-qubit registers `(a, F)` with
  `A |x⟩_a |j⟩_F = |x⟩_a |(j + x) mod 2^b⟩_F` for all `x, j ∈ [0, 2^b)` (addition in `Fin (2^b)`
  is addition modulo `2^b`). Such an `A` is the permutation matrix of that map, hence unitary.
* `⊗_{j<b} CNOT_{c, F_j}` flips every bit of `F` when the control qubit `c` is `1`; on the value
  this is the bitwise complement `j ↦ 2^b − 1 − j` (`Fin.rev`).
* For a vector `v` on `(a, c)` (resp. `(a, (ctrl, tgt))`), `withF v` is `v` with the
  phase-gradient register in `|F_b⟩` inserted as the middle tensor factor.
-/

/-- The phase-gradient (Fourier resource) state `|F_b⟩ = 2^{-b/2} Σ_j e^{-2πij/2^b}|j⟩`. -/
def fourierState (b : ℕ) : Fin (2 ^ b) → ℂ := fun j =>
  ((Real.sqrt ((2 : ℝ) ^ b))⁻¹ : ℂ) *
    Complex.exp (-(2 * Real.pi * Complex.I * (j : ℕ) / (2 ^ b : ℂ)))

/-- `A` is a `b`-bit quantum-quantum adder on `(a, F)`:
`A |x⟩|j⟩ = |x⟩|(j + x) mod 2^b⟩` for all basis values. -/
def IsAdder (b : ℕ) (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) :
    Prop :=
  ∀ x j : Fin (2 ^ b), A *ᵥ Pi.single (x, j) 1 = Pi.single (x, j + x) 1

/-- The phase `e^{i2πx/2^b}` kicked back by the adder (eq. (E3)). -/
def kickPhase (b : ℕ) (x : Fin (2 ^ b)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℕ) / (2 ^ b : ℂ))

/-- The angle `θ_x = 2πx/2^b` of Lemmas 5 and 6. -/
def gradAngle (b : ℕ) (x : Fin (2 ^ b)) : ℝ :=
  2 * Real.pi * (x : ℕ) / 2 ^ b

/-- The product state `|x⟩_a ⊗ |F_b⟩_F` on `(a, F)`. -/
def addrTimesF (b : ℕ) (x : Fin (2 ^ b)) : Fin (2 ^ b) × Fin (2 ^ b) → ℂ :=
  fun yj => (if yj.1 = x then 1 else 0) * fourierState b yj.2

/-- Insert `|F_b⟩` as the middle factor: `(withF v)(x, j, c) = v(x, c) · F_b(j)`. -/
def withF {κ : Type} (b : ℕ) (v : Fin (2 ^ b) × κ → ℂ) : Fin (2 ^ b) × Fin (2 ^ b) × κ → ℂ :=
  fun xjc => v (xjc.1, xjc.2.2) * fourierState b xjc.2.1

/-- `⊗_{j<b} CNOT_{c,F_j}` on `(a, F, c)`: complement every bit of `F` when `c = 1`. -/
def cnotFan (b : ℕ) :
    Matrix (Fin (2 ^ b) × Fin (2 ^ b) × Bool) (Fin (2 ^ b) × Fin (2 ^ b) × Bool) ℂ :=
  Matrix.of fun r s =>
    if r = (s.1, (if s.2.2 then Fin.rev s.2.1 else s.2.1), s.2.2) then 1 else 0

/-- The adder `A` on `(a, F)` tensored with the identity on `c`. -/
def adderOnAFC (b : ℕ) (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) :
    Matrix (Fin (2 ^ b) × Fin (2 ^ b) × Bool) (Fin (2 ^ b) × Fin (2 ^ b) × Bool) ℂ :=
  Matrix.of fun r s => if r.2.2 = s.2.2 then A (r.1, r.2.1) (s.1, s.2.1) else 0

/-- `⊗_{j<b} CNOT_{tgt,F_j}` on `(a, F, (ctrl, tgt))`: complement every bit of `F` when the
target qubit is `1`. -/
def cnotFanTgt (b : ℕ) :
    Matrix (Fin (2 ^ b) × Fin (2 ^ b) × (Bool × Bool))
      (Fin (2 ^ b) × Fin (2 ^ b) × (Bool × Bool)) ℂ :=
  Matrix.of fun r s =>
    if r = (s.1, (if s.2.2.2 then Fin.rev s.2.1 else s.2.1), s.2.2) then 1 else 0

/-- The controlled adder `|0⟩⟨0|_ctrl ⊗ I + |1⟩⟨1|_ctrl ⊗ A` on `(a, F, (ctrl, tgt))`
(identity on `tgt`). -/
def ctrlAdder (b : ℕ) (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) :
    Matrix (Fin (2 ^ b) × Fin (2 ^ b) × (Bool × Bool))
      (Fin (2 ^ b) × Fin (2 ^ b) × (Bool × Bool)) ℂ :=
  Matrix.of fun r s =>
    if r.2.2 = s.2.2 then
      (if r.2.2.1 then A (r.1, r.2.1) (s.1, s.2.1)
       else (if (r.1, r.2.1) = (s.1, s.2.1) then 1 else 0))
    else 0

end DenserPlanarSC


