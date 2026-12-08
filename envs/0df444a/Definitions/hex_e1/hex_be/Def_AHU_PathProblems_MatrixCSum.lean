-- Prove2me | Definitions.hex_e1.hex_be.Def_AHU_PathProblems_MatrixCSum
-- name    : AHU_PathProblems_MatrixCSum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:27.833316+00:00
-- url     : https://prove2.me/theorems/e1bea410-a3e2-50b6-a621-7296cb38a447
-- title:
--   Countable sums of $n\times n$ matrices, taken entrywise
-- statement:
--   $M_n$ is the set of $n\times n$ matrices over $S$, with matrix addition $+_n$, matrix multiplication $\cdot_n$, the zero matrix $0_n$ and the identity matrix $I_n$ (Mathlib's `Matrix (Fin n) (Fin n) S`). The countable sum of a family $(M_k)_{k\in\iota}$ of matrices is the matrix whose $ij$th entry is $\sum_k (M_k)_{ij}$. With it, $A^*=\sum_{i\ge0}A^i$ is the closure in $M_n$ used in Lemma 5.11.
--
--   **Formalization Note** The book does not say what the infinite sum of matrices is. In a closed semiring the countable sum is the least upper bound for $a\le b\iff a+b=b$. In $M_n$ that order is entrywise, so any countable sum that makes $M_n$ a closed semiring is the entrywise one.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.9, p. 202 (M_n and the closure A*_G)

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring

namespace AHU.PathProblems

/-!
# Countable sums of `n × n` matrices (AHU 1974, §5.9, p. 202)

`M_n` is the set of `n × n` matrices over `S` (`Matrix (Fin n) (Fin n) S`), with Mathlib's
matrix addition `+_n`, multiplication `·_n`, zero matrix `0_n` and identity `I_n = 1`. The
countable sum of a family of matrices is taken entry by entry; this is the sum used for the
closure `A* = Σ_{i ≥ 0} Aⁱ` in the proof of Lemma 5.11 (p. 202).
-/

universe u

/-- Entrywise countable sums of `n × n` matrices: `(Σ_k M_k)_{ij} = Σ_k (M_k)_{ij}`. -/
instance matrixCountableSum {S : Type u} [CountableSum S] (n : ℕ) :
    CountableSum (Matrix (Fin n) (Fin n) S) where
  csum f := Matrix.of fun i j => csum (fun k => f k i j)

end AHU.PathProblems


