-- Prove2me | Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
-- name    : LeeYangTensors_Qubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:49.233265+00:00
-- url     : https://prove2.me/theorems/71024264-292a-5582-89c5-37dec21a7fa3
-- title:
--   Qubit operators: Paulis, $H^{\otimes n}$, $X^{\otimes n}$, density matrices, Pauli channels, equatorial measurements
-- statement:
--   Qubit-level objects used in Sections 2-3 of the paper, all as matrices indexed by computational-basis bit strings $x\in\{0,1\}^n$:
--
--   1. the Pauli matrices $X,Y,Z$ and the projector $|1\rangle\langle1|$;
--   2. a single-qubit operator $U$ acting on qubit $i$ (tensored with the identity elsewhere), and a two-qubit operator acting on qubits $i\neq j$;
--   3. $X^{\otimes n}$, with $\langle x|X^{\otimes n}|y\rangle=1$ iff $y=\bar x$, and the $n$-fold Hadamard $\langle x|H^{\otimes n}|y\rangle=2^{-n/2}(-1)^{x\cdot y}$;
--   4. an $n$-qubit **density matrix**: a positive semidefinite matrix of trace $1$;
--   5. the single-qubit **Pauli channel** $\mathcal E_{\vec p}(\rho)=p_0\rho+p_1X\rho X+p_2Y\rho Y+p_3Z\rho Z$ applied to qubit $i$ of an $n$-qubit matrix;
--   6. the **post-selective equatorial measurement** $M_\theta$ of qubit $i$: apply $|\theta\rangle\langle\theta|$ with $|\theta\rangle=(|0\rangle+e^{i\theta}|1\rangle)/\sqrt2$ to qubit $i$ and discard it, so that
--   $$
--   (M_\theta\psi)_{x'}=\tfrac{1}{\sqrt2}\bigl(\psi_{x'[i\leftarrow0]}+e^{-i\theta}\psi_{x'[i\leftarrow1]}\bigr);
--   $$
--   7. the product vector $|z\rangle=\bigotimes_{a}(|0\rangle+z_a^*|1\rangle)$ and the Hermitian operator $P=|z\rangle\langle z|-X^{\otimes n}|z^*\rangle\langle z^*|X^{\otimes n}$ of Lemma 7.
--   8. the **Choi matrix** $C(\mathcal E)=(\mathcal E\otimes I)|\Omega\rangle\langle\Omega|$ of a single-qubit map, $|\Omega\rangle=|00\rangle+|11\rangle$ (unnormalized), and a channel **in $LY(r)$**: one whose Choi matrix, read as a 4-index tensor, lies in $LY(r)$.
--
--   These definitions let the statements about channels, observables and measurements be phrased directly on matrices.
--
--   **Formalization Note** The Pauli channel is written out on matrices; it is the same map as the paper's $(\mathcal E_{\vec p}\otimes I_{n-1})(\rho)$ with the channel on qubit $i$.
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Eq. (8) p. 5; Choi matrix and Pauli channel p. 6; Pauli X basis pp. 7-8; Lemma 7 p. 10

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

/-!
Qubit operators used in arXiv:2602.03605v1, Sections 2-3 (pp. 5-10): Pauli matrices,
single- and two-qubit operators embedded in `n` qubits, `X^{⊗n}`, `H^{⊗n}`, density matrices,
single-qubit Pauli channels, post-selective equatorial measurements, product kets `|z⟩`.
-/

namespace LeeYangTensors

open ComplexConjugate
open scoped ComplexOrder

noncomputable section

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- The projector `|1⟩⟨1|`. -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- A single-qubit operator `U` applied to qubit `i`, tensored with the identity on the
other qubits. -/
def onQubit {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix n :=
  Matrix.of fun x y => if (∀ k, k ≠ i → x k = y k) then U (x i) (y i) else 0

/-- A two-qubit operator `U` (indexed by the pair of bits `(x_i, x_j)`) applied to qubits
`i ≠ j`, tensored with the identity on the other qubits. -/
def onPair {n : ℕ} (i j : Fin n) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    QubitMatrix n :=
  Matrix.of fun x y => if (∀ k, k ≠ i → k ≠ j → x k = y k) then U (x i, x j) (y i, y j) else 0

/-- `X^{⊗n}`: `⟨x|X^{⊗n}|y⟩ = 1` iff `y` is the complement of `x`. -/
def xAll (n : ℕ) : QubitMatrix n :=
  Matrix.of fun x y => if y = flipBits x then 1 else 0

/-- The `n`-fold Hadamard `H^{⊗n}`: `⟨x|H^{⊗n}|y⟩ = 2^{-n/2} (-1)^{x·y}`. -/
def hadamardN (n : ℕ) : QubitMatrix n :=
  Matrix.of fun x y =>
    ((Real.sqrt 2)⁻¹ ^ n : ℝ) * (-1 : ℂ) ^ (∑ a, (x a).val * (y a).val)

/-- An `n`-qubit density matrix: positive semidefinite with unit trace. -/
def IsDensity {n : ℕ} (ρ : QubitMatrix n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The single-qubit Pauli channel `E_p(ρ) = p_0 ρ + p_1 XρX + p_2 YρY + p_3 ZρZ` applied to
qubit `i` of an `n`-qubit matrix (`E_p ⊗ I` on the other qubits). -/
def pauliChannel {n : ℕ} (p : Fin 4 → ℝ) (i : Fin n) (ρ : QubitMatrix n) : QubitMatrix n :=
  (p 0 : ℂ) • ρ
    + (p 1 : ℂ) • (onQubit i pauliX * ρ * onQubit i pauliX)
    + (p 2 : ℂ) • (onQubit i pauliY * ρ * onQubit i pauliY)
    + (p 3 : ℂ) • (onQubit i pauliZ * ρ * onQubit i pauliZ)

/-- The Choi matrix of a single-qubit map `E` (p. 6): `C(E) = (E ⊗ I)|Ω⟩⟨Ω|` with the
unnormalized `|Ω⟩ = |00⟩ + |11⟩`, i.e. `C(E) = ∑_{a,b} E(|a⟩⟨b|) ⊗ |a⟩⟨b|`. As a two-qubit matrix
(qubit 1 = index `0`, the channel's output; qubit 2 = index `1`) its entry at rows `x`, columns `y`
is `⟨x_1|E(|x_2⟩⟨y_2|)|y_1⟩`. -/
def choiMatrix (E : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix 2 :=
  Matrix.of fun x y => E (Matrix.of fun a b => if a = x 1 ∧ b = y 1 then 1 else 0) (x 0) (y 0)

/-- A single-qubit channel `E` is in `LY(r)` iff its Choi matrix is (p. 6). -/
def IsLYChannel (r : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsLY r (opTensor (choiMatrix E))

/-- Post-selective equatorial measurement `M_θ` of qubit `i` (Eq. (8)): apply `|θ⟩⟨θ|`,
`|θ⟩ = (|0⟩ + e^{iθ}|1⟩)/√2`, to qubit `i` and discard it, i.e. contract index `i` with
`⟨θ| = (⟨0| + e^{-iθ}⟨1|)/√2`. -/
def equatorialMeasure {k : ℕ} (θ : ℝ) (i : Fin (k + 1)) (ψ : Tensor (k + 1)) : Tensor k :=
  fun x => ((Real.sqrt 2)⁻¹ : ℂ) *
    (ψ (Fin.insertNth i 0 x) + Complex.exp (-(θ : ℂ) * Complex.I) * ψ (Fin.insertNth i 1 x))

/-- The product vector `|z⟩ = ⊗_a (|0⟩ + z_a^* |1⟩)` (Lemma 7): `⟨x|z⟩ = ∏_{a: x_a = 1} z_a^*`. -/
def prodKet {n : ℕ} (z : Fin n → ℂ) : Tensor n :=
  fun x => ∏ a, if x a = 1 then conj (z a) else 1

/-- The operator of Lemma 7: `P = |z⟩⟨z| − X^{⊗n}|z^*⟩⟨z^*|X^{⊗n}`, where
`|z^*⟩ = ⊗_a (|0⟩ + z_a |1⟩)` and `(X^{⊗n} v)_x = v_{x̄}`. -/
def lemma7Operator {n : ℕ} (z : Fin n → ℂ) : QubitMatrix n :=
  Matrix.of fun x y =>
    prodKet z x * conj (prodKet z y)
      - prodKet (fun a => conj (z a)) (flipBits x) * conj (prodKet (fun a => conj (z a)) (flipBits y))

end

end LeeYangTensors


