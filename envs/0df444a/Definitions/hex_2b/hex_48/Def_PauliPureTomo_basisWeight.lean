-- Prove2me | Definitions.hex_2b.hex_48.Def_PauliPureTomo_basisWeight
-- name    : PauliPureTomo_basisWeight
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:34.831199+00:00
-- url     : https://prove2.me/theorems/2b485347-b3b7-548e-97e4-a73dd65329ca
-- title:
--   Pauli observable and Pauli product-basis measurements
-- statement:
--   Pauli strings $P\in\{I,X,Y,Z\}^{\otimes n}$ are words in four letters with the tensor-product matrix $P=\bigotimes_j P_j$. Two measurement models appear (footnote 3, p. 2):
--
--   - **Pauli observable measurement** (Definition 13, p. 14): measuring $P$ on one copy of a state $\rho$ returns $X\in\{\pm1\}$ with $\Pr[X=\pm1]=\tfrac12(1\pm\operatorname{Tr}(\rho P))$, so $\mathbb E[X]=\operatorname{Tr}(\rho P)$.
--   - **Pauli product-basis measurement**: for a basis $b\in\{X,Y,Z\}^n$, measuring one copy of a pure state $\psi$ returns $s\in\{\pm1\}^n$ with probability $\langle\psi|\bigotimes_j\tfrac12(I+s_j\sigma_{b_j})|\psi\rangle$.
--
--   Also $\langle\psi|P|\psi\rangle$ denotes the (real) expectation of $P$ in $\psi$.
--
--   **Formalization Note** Pauli strings are the published `LindbladTolerant.Testing.Pauli n = Fin n → Fin 4` ($0,1,2,3=I,X,Y,Z$) with matrix `pauliMatrix`; basis letters are `Fin 3` ($0,1,2=X,Y,Z$). An outcome sign is encoded by a bit $b$ with $\mathrm{sgn}(b)=+1$ for `false` and $-1$ for `true`, so a $Z$ outcome is the computational-basis bit.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, footnote 3, p. 2; Definition 13, p. 14

import Mathlib
import Definitions.hex_1e.hex_6a.Def_PauliPureTomo_dF

/-!
# Pauli observable and Pauli product-basis measurements

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, footnote 3 (p. 2) and Definition 13
(p. 14).

* Measuring the Pauli observable `P ∈ {I,X,Y,Z}^{⊗n}` on a copy of `ρ` returns `±1` with
  `Pr[±1] = (1 ± Tr(ρP))/2`, so `E[X] = Tr(ρP)` (Definition 13).
* Measuring a copy of `ρ` in the Pauli product basis `b ∈ {X,Y,Z}^n` returns
  `s ∈ {±1}^n` with probability `Tr(ρ ⊗_j (I + s_j σ_{b_j})/2)` (footnote 3).

Outcomes are encoded by `Bool`: `false ↦ +1`, `true ↦ −1` (`sgn`), so the outcome of a
`Z` measurement is the computational basis bit. Pauli letters are the published
`LindbladTolerant.Testing.Pauli n = Fin n → Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`) with matrix
`pauliMatrix`; basis letters are `Fin 3` (`0 = X, 1 = Y, 2 = Z`).
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing

/-- The sign of an outcome bit: `false ↦ +1`, `true ↦ −1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- Definition 13 (p. 14): the probability that measuring the Pauli observable `P` on one copy
of `ρ` returns the outcome `sgn b`, namely `(1 + sgn b · Tr(ρP))/2`. -/
def obsWeight {n : ℕ} (ρ : Op (Qubits n)) (P : Pauli n) (b : Bool) : ℝ :=
  (1 + sgn b * (pauliMatrix P * ρ).trace.re) / 2

/-- The expectation `⟨ψ|P|ψ⟩` of a Pauli string in a vector (real for Hermitian `P`). -/
def pureExpect {n : ℕ} (ψ : Vec n) (P : Pauli n) : ℝ :=
  (inner ψ ((pauliMatrix P).mulVec ψ)).re

/-- A Pauli product basis `b ∈ {X,Y,Z}^n`: `0 = X, 1 = Y, 2 = Z`. -/
abbrev PBasis (n : ℕ) := Fin n → Fin 3

/-- The Pauli letter (`Fin 4`) of a basis letter. -/
def basisLetter (c : Fin 3) : Fin 4 := ⟨c.val + 1, by omega⟩

/-- The effect `⊗_j (I + s_j σ_{b_j})/2` of the outcome `s` in the basis `b`. -/
def basisEffect {n : ℕ} (B : PBasis n) (s : Qubits n) : Op (Qubits n) :=
  fun x y => ∏ j, (((if x j = y j then 1 else 0) +
    (sgn (s j) : ℂ) * onePauli (basisLetter (B j)) (x j) (y j)) / 2)

/-- Footnote 3 (p. 2): the probability `⟨ψ| ⊗_j (I + s_j σ_{b_j})/2 |ψ⟩` that measuring one copy
of the pure state `ψ` in the Pauli product basis `B` gives the outcome `s`. -/
def basisWeight {n : ℕ} (ψ : Vec n) (B : PBasis n) (s : Qubits n) : ℝ :=
  (inner ψ ((basisEffect B s).mulVec ψ)).re

end PauliPureTomo


