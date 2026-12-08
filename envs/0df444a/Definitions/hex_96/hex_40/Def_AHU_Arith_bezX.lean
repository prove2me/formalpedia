-- Prove2me | Definitions.hex_96.hex_40.Def_AHU_Arith_bezX
-- name    : AHU_Arith_bezX
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:38.284477+00:00
-- url     : https://prove2.me/theorems/96401af5-f001-5956-8c49-8893e5df311e
-- title:
--   Extended Euclidean algorithm (Algorithm 8.6, Fig. 8.6)
-- statement:
--   Algorithm 8.6 (Fig. 8.6): $x_0=1$, $y_0=0$, $x_1=0$, $y_1=1$, $i=1$; while $a_i$ does not divide $a_{i-1}$: $q=\lfloor a_{i-1}/a_i\rfloor$, $a_{i+1}=a_{i-1}-qa_i$, $x_{i+1}=x_{i-1}-qx_i$, $y_{i+1}=y_{i-1}-qy_i$, $i=i+1$; finally write $a_i,x_i,y_i$.
--
--   **Formalization Note** Over an arbitrary Euclidean domain; $\lfloor a/b\rfloor$ is the Euclidean quotient, so line 4 produces the remainder sequence `remSeq`. `bezX`, `bezY` are the sequences $x_i,y_i$ (defined for all $i$); `ExtEuclidOutput a₀ a₁ g x y` says the loop stops at the first $i\ge1$ with $a_i\mid a_{i-1}$ and writes $(g,x,y)=(a_i,x_i,y_i)$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Algorithm 8.6, Fig. 8.6, p. 301

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq

/-!
The extended Euclidean algorithm (Algorithm 8.6, Fig. 8.6) — Aho, Hopcroft & Ullman, *The Design
and Analysis of Computer Algorithms* (1974), §8.8, p. 301.

Fig. 8.6:
```
1.  x₀ ← 1; y₀ ← 0; x₁ ← 0; y₁ ← 1; i ← 1;
2.  while a_i does not divide a_{i−1} do
      begin
3.      q ← ⌊a_{i−1}/a_i⌋;
4.      a_{i+1} ← a_{i−1} − q * a_i;
5.      x_{i+1} ← x_{i−1} − q * x_i;
6.      y_{i+1} ← y_{i−1} − q * y_i;
7.      i ← i + 1
      end
8.  write a_i; write x_i; write y_i
```
The sequences are defined over an arbitrary Euclidean domain (`⌊a/b⌋` is the Euclidean quotient
`a / b`, so line 4 computes `a_{i−1} mod a_i`, the remainder sequence `remSeq`).  The values
`x_i, y_i` are defined for every `i`; the algorithm computes them for `i` up to the index at which
the loop stops.
-/

namespace AHU.Arith

variable {R : Type*} [EuclideanDomain R]

/-- The `x_i` of Algorithm 8.6 (lines 1 and 5): `x₀ = 1`, `x₁ = 0`,
`x_{i+1} = x_{i−1} − ⌊a_{i−1}/a_i⌋ · x_i`. -/
noncomputable def bezX (a₀ a₁ : R) : ℕ → R
  | 0 => 1
  | 1 => 0
  | (i + 2) => bezX a₀ a₁ i - (remSeq a₀ a₁ i / remSeq a₀ a₁ (i + 1)) * bezX a₀ a₁ (i + 1)

/-- The `y_i` of Algorithm 8.6 (lines 1 and 6): `y₀ = 0`, `y₁ = 1`,
`y_{i+1} = y_{i−1} − ⌊a_{i−1}/a_i⌋ · y_i`. -/
noncomputable def bezY (a₀ a₁ : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | (i + 2) => bezY a₀ a₁ i - (remSeq a₀ a₁ i / remSeq a₀ a₁ (i + 1)) * bezY a₀ a₁ (i + 1)

/-- Algorithm 8.6 on input `(a₀, a₁)` writes `g, x, y` (line 8): the loop of line 2 stops at the
first `i ≥ 1` such that `a_i` divides `a_{i−1}`, and the output is `(a_i, x_i, y_i)`. -/
def ExtEuclidOutput (a₀ a₁ g x y : R) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ (∀ j : ℕ, 1 ≤ j → j < i → ¬ remSeq a₀ a₁ j ∣ remSeq a₀ a₁ (j - 1)) ∧
    remSeq a₀ a₁ i ∣ remSeq a₀ a₁ (i - 1) ∧
    g = remSeq a₀ a₁ i ∧ x = bezX a₀ a₁ i ∧ y = bezY a₀ a₁ i

end AHU.Arith


