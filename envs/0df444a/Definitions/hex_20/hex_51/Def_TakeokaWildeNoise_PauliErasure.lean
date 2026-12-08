-- Prove2me | Definitions.hex_20.hex_51.Def_TakeokaWildeNoise_PauliErasure
-- name    : TakeokaWildeNoise_PauliErasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:31.918681+00:00
-- url     : https://prove2.me/theorems/20519313-e777-50d3-8b24-7923580f2aa1
-- title:
--   Weyl–Heisenberg (Pauli) channels, erasure channels and their environment dilations
-- statement:
--   1. On $\mathbb C^d$, the $d^2$ Weyl–Heisenberg operators are $U^{(a,b)}=X^aZ^b$ with $X|k\rangle=|k+1\bmod d\rangle$ and $Z|k\rangle=\omega^k|k\rangle$, $\omega=e^{2\pi i/d}$. The Pauli channel is $\rho\mapsto\sum_ip_iU^i\rho U^{i\dagger}$; its environment state is $\sum_ip_i|i\rangle\langle i|_E$ and its controlled unitary is $\sum_iU^i_A\otimes|i\rangle\langle i|_E$.
--   2. Erasure: $A=E_2=\mathbb C^d\oplus\mathbb C|e\rangle$, where the flag $|e\rangle$ is orthogonal to the input space, and $E_1=\mathbb C^2$. The environment state is $(\sum_ip_i|i\rangle\langle i|_{E_1})\otimes|e\rangle\langle e|_{E_2}$ and the unitary on $A\otimes(E_1\otimes E_2)$ is $U=|0\rangle\langle0|_{E_1}\otimes I_{AE_2}+|1\rangle\langle1|_{E_1}\otimes\mathrm{SWAP}_{AE_2}$. The erasure channel is $L\mapsto p_0L+p_1\operatorname{Tr}(L)|e\rangle\langle e|$.
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, p. 7

import Mathlib

/-!
# Pauli and erasure channels and their environment dilations

Takeoka and Wilde, arXiv:1611.09165v1, p. 7 (last paragraph of the teleportation discussion).

* `pauliOp d (a, b) = X^a Z^b` on `ℂ^d` (`Fin d`), the `d²` Weyl–Heisenberg (generalized Pauli)
  operators: `X|k⟩ = |k+1 mod d⟩`, `Z|k⟩ = ω^k|k⟩`, `ω = e^{2πi/d}`; matrix entries
  `⟨j|X^aZ^b|k⟩ = ω^{bk}` if `j = k + a (mod d)`, else `0`.
* `pauliChannel p ρ = ∑ᵢ pᵢ Uⁱ ρ Uⁱ†`.
* `pauliEnvState p = ∑ᵢ pᵢ|i⟩⟨i|_E` and `pauliCtrl d = ∑ᵢ Uⁱ_A ⊗ |i⟩⟨i|_E` (on `A ⊗ E`,
  `E = ℂ^{d²}` indexed by `Fin d × Fin d`).
* Erasure: the input space `A` and the register `E₂` are `ℂ^d ⊕ ℂ|e⟩`, indexed by
  `Option (Fin d)` (`none ↦ |e⟩`, the erasure flag orthogonal to the input), `E₁ = ℂ²`.
  `erasureEnvState p = (∑ᵢ pᵢ|i⟩⟨i|_{E₁}) ⊗ |e⟩⟨e|_{E₂}` and
  `erasureUnitary d = |0⟩⟨0|_{E₁} ⊗ I_{AE₂} + |1⟩⟨1|_{E₁} ⊗ SWAP_{AE₂}`, as a matrix on
  `A ⊗ (E₁ ⊗ E₂)`; the output `B` is the `A` register and `E' = E₁ ⊗ E₂` is traced out.
* `erasureChannel p L = p₀ L + p₁ Tr(L)|e⟩⟨e|`.
-/

noncomputable section

open scoped ComplexConjugate

namespace TakeokaWildeNoise

/-- The Weyl–Heisenberg operator `X^a Z^b` on `ℂ^d`. -/
def pauliOp (d : ℕ) (i : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun j k => if (j : ℕ) = ((k : ℕ) + (i.1 : ℕ)) % d then
    Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℕ) * (k : ℕ) : ℂ) / (d : ℂ)) else 0

/-- The Pauli channel `ρ ↦ ∑ᵢ pᵢ Uⁱ ρ Uⁱ†`. -/
def pauliChannel {d : ℕ} (p : Fin d × Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (p i : ℂ) • (pauliOp d i * ρ * (pauliOp d i).conjTranspose)

/-- The environment state `∑ᵢ pᵢ|i⟩⟨i|_E` of the Pauli dilation. -/
def pauliEnvState {d : ℕ} (p : Fin d × Fin d → ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.diagonal (fun i => (p i : ℂ))

/-- The controlled unitary `∑ᵢ Uⁱ_A ⊗ |i⟩⟨i|_E` on `A ⊗ E`. -/
def pauliCtrl (d : ℕ) : Matrix (Fin d × (Fin d × Fin d)) (Fin d × (Fin d × Fin d)) ℂ :=
  fun x y => if x.2 = y.2 then pauliOp d x.2 x.1 y.1 else 0

/-- The environment state `(∑ᵢ pᵢ|i⟩⟨i|_{E₁}) ⊗ |e⟩⟨e|_{E₂}` of the erasure dilation. -/
def erasureEnvState {d : ℕ} (p : Fin 2 → ℝ) :
    Matrix (Fin 2 × Option (Fin d)) (Fin 2 × Option (Fin d)) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2 = none ∧ y.2 = none then (p x.1 : ℂ) else 0

/-- `|0⟩⟨0|_{E₁} ⊗ I_{AE₂} + |1⟩⟨1|_{E₁} ⊗ SWAP_{AE₂}` on `A ⊗ (E₁ ⊗ E₂)`. -/
def erasureUnitary (d : ℕ) :
    Matrix (Option (Fin d) × (Fin 2 × Option (Fin d)))
      (Option (Fin d) × (Fin 2 × Option (Fin d))) ℂ :=
  fun x y =>
    if x.2.1 ≠ y.2.1 then 0
    else if x.2.1 = 0 then (if x.1 = y.1 ∧ x.2.2 = y.2.2 then 1 else 0)
    else (if x.1 = y.2.2 ∧ x.2.2 = y.1 then 1 else 0)

/-- The erasure channel `L ↦ p₀ L + p₁ Tr(L) |e⟩⟨e|` on `ℂ^d ⊕ ℂ|e⟩`. -/
def erasureChannel {d : ℕ} (p : Fin 2 → ℝ) (L : Matrix (Option (Fin d)) (Option (Fin d)) ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ :=
  (p 0 : ℂ) • L + ((p 1 : ℂ) * L.trace) • Matrix.single none none 1

end TakeokaWildeNoise


