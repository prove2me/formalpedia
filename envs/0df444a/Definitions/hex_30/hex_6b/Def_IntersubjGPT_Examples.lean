-- Prove2me | Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples
-- name    : IntersubjGPT_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:02.149423+00:00
-- url     : https://prove2.me/theorems/306b2032-c8f6-59e3-9cf9-df87057766da
-- title:
--   The square model (Example 3) and the five-dimensional system of Example 4
-- statement:
--   **Example 3 (square model, gbit).** $S=\{(x_1,x_2,x_3)\in\mathbb R^3:-x_3\le x_1\le x_3,\ -x_3\le x_2\le x_3,\ x_3=1\}$, $B=(b_+,b_-)$ and $C=(c_+,c_-)$ with
--   $$b_\pm(x)=\tfrac12(x_3\pm x_1),\qquad c_\pm(x)=\tfrac12(x_3\pm x_2),$$
--   and $A=\tfrac12B+\tfrac12C$ (outcome-wise mixture).
--
--   **Example 4.** $S=\{x\in\mathbb R^5: x_i\ge0\ (i=1,\dots,5),\ x_5\le x_1+x_4,\ x_5\le x_2+x_3,\ x_1+x_2+x_3+x_4=1\}$, $A=(a_1,a_2,a_3,a_4)$ with $a_i(x)=x_i$, $B=(a_1+a_2,a_3+a_4)$, $C=(a_1+a_3,a_2+a_4)$, the vectors $s_i=(\delta_{1i},\delta_{2i},\delta_{3i},\delta_{4i},0)$, and $A$ read as a family over the outcome pairs of $(B,C)$: $a_1\leftrightarrow(1,1)$, $a_2\leftrightarrow(1,2)$, $a_3\leftrightarrow(2,1)$, $a_4\leftrightarrow(2,2)$.
--
--   These are the concrete systems of the counterexamples in the End Matter.
--
--   **Formalization Note** Coordinates and outcomes are $0$-based: $x_1$ is `x 0`, the outcome $+$ is `0`, $a_{i}$ is `ex4A (i-1)`, $s_i$ is `ex4StateVec (i-1)`.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Example 3 p. 8 (proof p. 13), Example 4 p. 8 (proof pp. 13-14)

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

/-!
The concrete GPT systems and measurements of Examples 3 and 4 (Umekawa, Ono, Arai,
arXiv:2603.01575v2, p. 8; proofs pp. 13-14).

Coordinates are `0`-based: the paper's `(x₁, x₂, x₃) ∈ ℝ³` is `x : Fin 3 → ℝ` with
`x₁ = x 0, x₂ = x 1, x₃ = x 2`; likewise `(x₁, …, x₅) ∈ ℝ⁵` is `x : Fin 5 → ℝ`, and the
paper's outcome `i ∈ {1, 2, 3, 4}` of Example 4 is `i - 1 : Fin 4`.
-/

namespace IntersubjGPT

noncomputable section

section Example3

/-- The square model (gbit) of Example 3:
`S = {(x₁, x₂, x₃) ∈ ℝ³ | −x₃ ≤ x₁ ≤ x₃, −x₃ ≤ x₂ ≤ x₃, x₃ = 1}`. -/
def squareState : Set (Fin 3 → ℝ) :=
  {x | -x 2 ≤ x 0 ∧ x 0 ≤ x 2 ∧ -x 2 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 = 1}

/-- `b±(x) = ½(x₃ ± x₁)` (Example 3): `B = (b₊, b₋)`, outcome `0` is `+`, outcome `1` is `−`. -/
def squareB : Fin 2 → squareState → ℝ :=
  ![fun s => (1 / 2) * ((s : Fin 3 → ℝ) 2 + (s : Fin 3 → ℝ) 0),
    fun s => (1 / 2) * ((s : Fin 3 → ℝ) 2 - (s : Fin 3 → ℝ) 0)]

/-- `c±(x) = ½(x₃ ± x₂)` (Example 3): `C = (c₊, c₋)`. -/
def squareC : Fin 2 → squareState → ℝ :=
  ![fun s => (1 / 2) * ((s : Fin 3 → ℝ) 2 + (s : Fin 3 → ℝ) 1),
    fun s => (1 / 2) * ((s : Fin 3 → ℝ) 2 - (s : Fin 3 → ℝ) 1)]

/-- The measurement `A = ½B + ½C` of Example 3 (outcome-wise mixture, p. 3). -/
def squareA : Fin 2 → squareState → ℝ :=
  mixture (1 / 2) squareB squareC

end Example3

section Example4

/-- The state space of Example 4:
`S = {x ∈ ℝ⁵ | 0 ≤ xᵢ (i = 1,…,5), x₅ ≤ x₁ + x₄, x₅ ≤ x₂ + x₃, x₁ + x₂ + x₃ + x₄ = 1}`. -/
def ex4State : Set (Fin 5 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 4 ≤ x 0 + x 3 ∧ x 4 ≤ x 1 + x 2 ∧ x 0 + x 1 + x 2 + x 3 = 1}

/-- `A = (a₁, a₂, a₃, a₄)` with `aᵢ(x) = xᵢ` (Example 4); `ex4A i` is the paper's `a_{i+1}`. -/
def ex4A : Fin 4 → ex4State → ℝ :=
  fun i s => (s : Fin 5 → ℝ) (Fin.castSucc i)

/-- `B = (a₁ + a₂, a₃ + a₄)` (Example 4). -/
def ex4B : Fin 2 → ex4State → ℝ :=
  ![ex4A 0 + ex4A 1, ex4A 2 + ex4A 3]

/-- `C = (a₁ + a₃, a₂ + a₄)` (Example 4). -/
def ex4C : Fin 2 → ex4State → ℝ :=
  ![ex4A 0 + ex4A 2, ex4A 1 + ex4A 3]

/-- `A` read as a family indexed by the outcome pairs of `(B, C)`: the outcome `(x, y)` of
`B × C` is `a_{2x + y + 1}`, i.e. `a₁ ↔ (1,1), a₂ ↔ (1,2), a₃ ↔ (2,1), a₄ ↔ (2,2)`. -/
def ex4AJoint : Fin 2 × Fin 2 → ex4State → ℝ :=
  fun p => ex4A ⟨2 * p.1.val + p.2.val, by omega⟩

/-- The vectors `sᵢ = (δ_{1,i}, δ_{2,i}, δ_{3,i}, δ_{4,i}, 0) ∈ ℝ⁵` of Example 4; `ex4StateVec i` is
the paper's `s_{i+1}`. -/
def ex4StateVec : Fin 4 → Fin 5 → ℝ :=
  fun i j => if j = Fin.castSucc i then 1 else 0

end Example4

end

end IntersubjGPT


