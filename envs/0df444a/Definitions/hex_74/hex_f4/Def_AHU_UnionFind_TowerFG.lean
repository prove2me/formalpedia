-- Prove2me | Definitions.hex_74.hex_f4.Def_AHU_UnionFind_TowerFG
-- name    : AHU_UnionFind_TowerFG
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:36.832819+00:00
-- url     : https://prove2.me/theorems/74f4e230-7312-586b-a9c0-ce0675180c8c
-- title:
--   The tower function $F$ and its inverse $G(n)$ (least $k$ with $F(k)\ge n$)
-- statement:
--   $F(0)=1$ and $F(i)=2^{F(i-1)}$ for $i>0$; $G(n)$ is the smallest integer $k\ge0$ such that $F(k)\ge n$.
--
--   So $F=1,2,4,16,65536,\dots$, $G(0)=G(1)=0$, $G(2)=1$, $G(3)=G(4)=2$, $G(5)=\dots=G(16)=3$.
--
--   **Formalization Note** $G$ is the least element of $\{k: n\le F(k)\}$ (`Nat.find`), which is nonempty because $k\le F(k)$ (proved in the module). This is the book's $G$, not the inverse Ackermann function.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §4.7, p. 133 (definition of F and G)

import Mathlib

namespace AHU.UnionFind

/-!
# The functions `F` and `G`

Aho, Hopcroft & Ullman (1974), §4.7, p. 133 (PDF 142):
`F(0) = 1`, `F(i) = 2^{F(i−1)}` for `i > 0`; `G(n)` is the smallest integer `k` such that
`F(k) ≥ n`.
-/

/-- `F(0) = 1`, `F(i) = 2^{F(i-1)}` (p. 133). -/
def F : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 ^ F i

/-- `k ≤ F(k)`, so the set defining `G(n)` is nonempty. -/
theorem le_F (k : ℕ) : k ≤ F k := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    show k + 1 ≤ 2 ^ F k
    have := Nat.lt_two_pow_self (n := F k)
    omega

/-- `G(n)`: the smallest integer `k` with `F(k) ≥ n` (p. 133). -/
def G (n : ℕ) : ℕ := Nat.find (⟨n, le_F n⟩ : ∃ k, n ≤ F k)

example : F 3 = 16 := by decide
example : F 4 = 65536 := by decide
example : G 1 = 0 := by rw [G, Nat.find_eq_iff]; decide
example : G 2 = 1 := by rw [G, Nat.find_eq_iff]; decide
example : G 16 = 3 := by rw [G, Nat.find_eq_iff]; decide
example : G 17 = 4 := by rw [G, Nat.find_eq_iff]; decide

end AHU.UnionFind


