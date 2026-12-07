-- Prove2me | Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum
-- name    : IntersubjGPT_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:23.887386+00:00
-- url     : https://prove2.me/theorems/3e1b76fe-4809-564f-a9df-5962fb0f8bf0
-- title:
--   Quantum effects, POVMs, PVMs, supports, qubit kets and Pauli operators
-- statement:
--   Let $H$ be a complex Hilbert space. A **quantum effect** is a bounded operator $b$ with $0\le b\le 1$ in the Loewner order ($b\le c$ iff $c-b$ is positive). A **POVM** $A=(a_x)_{x\in X}$ ($X$ finite) is a family of quantum effects with $\sum_x a_x=1$; it is a **PVM** if every $a_x$ is an orthogonal projection ($a_x^2=a_x=a_x^*$). The **support** of $a$ is $\mathrm{supp}(a)=\overline{\mathrm{ran}(a)}$ (equal to $\ker(a)^\perp$ for positive $a$, and to $\mathrm{ran}(a)$ in finite dimension).
--
--   On the qubit $\mathbb C^2$: $|0\rangle,|1\rangle$ is the standard basis, $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2$, $|\phi_\pm\rangle=\tfrac12|0\rangle\pm\tfrac{\sqrt3}{2}|1\rangle$, $|v\rangle\langle v|$ is $w\mapsto\langle v,w\rangle v$, the Pauli matrices are
--   $$\sigma_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad\sigma_2=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\quad\sigma_3=\begin{pmatrix}1&0\\0&-1\end{pmatrix},$$
--   $\lambda\cdot\sigma=\sum_i\lambda_i\sigma_i$ for $\lambda\in\mathbb R^3$, and the **unbiased two-outcome measurement** is $\big(\tfrac12(I+\lambda\cdot\sigma),\tfrac12(I-\lambda\cdot\sigma)\big)$.
--
--   With $V$ the bounded operators, $\mathcal E$ the quantum effects and $u=1$ this is the quantum instance of the effect-space notions.
--
--   **Formalization Note** Effects and measurements are stated at the operator level, which covers infinite-dimensional $H$ (where the set of density operators is not compact). $\mathbb C^2$ is `EuclideanSpace ℂ (Fin 2)` and matrices act through `Matrix.toEuclideanCLM`.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, quantum effects and POVMs p. 2, PVMs and Theorem 2 p. 3, supp p. 10, qubit kets p. 3 and Example 1 p. 8, Pauli matrices p. 4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements

/-!
Quantum theory as an instance of the effect-space definitions (Umekawa, Ono, Arai,
arXiv:2603.01575v2, p. 2, p. 3, p. 10): effects are the bounded operators `0 ≤ b ≤ 1` on a
complex Hilbert space `H` with the Loewner order, measurements are POVMs, PVMs are POVMs whose
elements are orthogonal projections, `supp(a)` is the closure of the range of `a`. The qubit
`ℂ²` objects used in the examples: `|0⟩, |1⟩, |±⟩`, the trine states `|ϕ±⟩` (Example 1, p. 8),
`|v⟩⟨v|`, the Pauli matrices (p. 4).
-/

namespace IntersubjGPT

open scoped InnerProductSpace

section Quantum

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Quantum effects (p. 2): positive operators bounded above by the identity, `0 ≤ b ≤ 1` in the
Loewner order (`0 ≤ b` iff `b` is positive). -/
def qEffects : Set (H →L[ℂ] H) :=
  {b | 0 ≤ b ∧ b ≤ 1}

variable {H}

/-- A (finite-outcome) **POVM** `A = (a_x)_{x ∈ X}`: quantum effects with `Σ_x a_x = 1`. -/
def IsPOVM {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) : Prop :=
  IsMeasurement (qEffects H) 1 A

/-- A **PVM**: a POVM every element of which is an orthogonal projection (`a_x² = a_x = a_x^*`). -/
def IsPVM {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) : Prop :=
  IsPOVM A ∧ ∀ x, IsStarProjection (A x)

/-- `supp(a)` (p. 10): the closure of the range of `a` (`= ker(a)^⊥` for positive `a`); in
finite dimension it is the range itself. -/
def supp (a : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range (a : H →ₗ[ℂ] H)).topologicalClosure

/-- `|v⟩⟨v|`: the operator `w ↦ ⟨v, w⟩ v`. -/
noncomputable def ketBra (v : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ v v

end Quantum

section Qubit

/-- The qubit Hilbert space `ℂ²`. -/
abbrev Qubit : Type := EuclideanSpace ℂ (Fin 2)

/-- `|0⟩`. -/
noncomputable def ket0 : Qubit := EuclideanSpace.single 0 1

/-- `|1⟩`. -/
noncomputable def ket1 : Qubit := EuclideanSpace.single 1 1

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def ketPlus : Qubit := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 + ket1)

/-- `|−⟩ = (|0⟩ − |1⟩)/√2`. -/
noncomputable def ketMinus : Qubit := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 - ket1)

/-- `|ϕ+⟩ = ½|0⟩ + (√3/2)|1⟩` (Example 1, p. 8). -/
noncomputable def ketPhiPlus : Qubit :=
  ((1 / 2 : ℝ) : ℂ) • ket0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) • ket1

/-- `|ϕ−⟩ = ½|0⟩ − (√3/2)|1⟩` (Example 1, p. 8). -/
noncomputable def ketPhiMinus : Qubit :=
  ((1 / 2 : ℝ) : ℂ) • ket0 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) • ket1

/-- The Pauli matrices `σ = (σ₁, σ₂, σ₃)` (p. 4), indexed by `Fin 3`:
`σ₁ = [[0,1],[1,0]]`, `σ₂ = [[0,-i],[i,0]]`, `σ₃ = [[1,0],[0,-1]]`. -/
def pauliMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli operators on `ℂ²`. -/
noncomputable def pauli (i : Fin 3) : Qubit →L[ℂ] Qubit :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) (pauliMatrix i)

/-- `λ · σ = λ₁σ₁ + λ₂σ₂ + λ₃σ₃` for `λ ∈ ℝ³`. -/
noncomputable def pauliDot (lam : Fin 3 → ℝ) : Qubit →L[ℂ] Qubit :=
  ∑ i, ((lam i : ℝ) : ℂ) • pauli i

/-- The unbiased two-outcome qubit measurement `(½(I + λ·σ), ½(I − λ·σ))` (p. 4, Proposition
S.5, p. 12). -/
noncomputable def unbiasedTwoOutcome (lam : Fin 3 → ℝ) : Fin 2 → Qubit →L[ℂ] Qubit :=
  ![((1 / 2 : ℝ) : ℂ) • (1 + pauliDot lam), ((1 / 2 : ℝ) : ℂ) • (1 - pauliDot lam)]

end Qubit

end IntersubjGPT


