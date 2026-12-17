-- Prove2me | Definitions.hex_1e.hex_86.Def_WilliamsSSE_Matrices
-- name    : WilliamsSSE_Matrices
-- status  : Definition
-- author  : @username
-- created : 2026-12-17T12:22:42.536842+00:00
-- url     : https://prove2.me/theorems/1e868c12-27f9-5a3c-a79e-40255c8ffa61
-- title:
--   Strong shift equivalence and shift equivalence over the nonnegative integers
-- statement:
--   An object is a pair consisting of an order $m\in\mathbb N$ and a matrix $A\in\mathbb N^{m\times m}$, where $0\in\mathbb N$. A list $x$ denotes the $m\times n$ rectangle whose entry $(i,j)$ is $x_{in+j}$, counting from zero and assigning zero to missing entries. Unused entries have no effect. A code $(m,x)$ specifies the square case $n=m$.
--
--   For objects of orders $m,n$, an elementary move is a factorization
--
--   $$
--   A=RS,\qquad B=SR,\qquad
--   R\in\mathbb N^{m\times n},\qquad S\in\mathbb N^{n\times m}.
--   $$
--
--   Strong shift equivalence means connection by finitely many such moves, allowing zero moves between equal objects. Shift equivalence requires an integer $\ell>0$ and matrices $R,S$ of these shapes satisfying
--
--   $$
--   AR=RB,\quad SA=BS,\quad RS=A^\ell,\quad SR=B^\ell.
--   $$
--
--   The two relations share one domain, including order zero. This makes it possible to compare their decision problems on the same finite inputs.
-- source:
--   K. H. Kim and F. W. Roush, The Williams conjecture is false for irreducible subshifts, Ann. of Math. 149 (1999), https://arxiv.org/pdf/math/9907095, §2, pp. 546–547. The size-zero convention extends the usual domain by the empty matrix. Row-major input convention adapted from QED-E206, https://floration.github.io/QED/#QED-E206.

import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace WilliamsSSE

abbrev Square := Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ

abbrev Code := ℕ × List ℕ

def rectangle (m n : ℕ) (xs : List ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j => xs.getD (i.val * n + j.val) 0

def decode (c : Code) : Square :=
  ⟨c.1, rectangle c.1 c.1 c.2⟩

def Elementary (A B : Square) : Prop :=
  ∃ R : Matrix (Fin A.1) (Fin B.1) ℕ, ∃ S : Matrix (Fin B.1) (Fin A.1) ℕ,
    A.2 = R * S ∧ B.2 = S * R

def SSE (A B : Square) : Prop :=
  Relation.ReflTransGen Elementary A B

def ShiftEquivalent (A B : Square) : Prop :=
  ∃ l : ℕ, 0 < l ∧
    ∃ R : Matrix (Fin A.1) (Fin B.1) ℕ, ∃ S : Matrix (Fin B.1) (Fin A.1) ℕ,
      A.2 * R = R * B.2 ∧ S * A.2 = B.2 * S ∧ R * S = A.2 ^ l ∧ S * R = B.2 ^ l

end WilliamsSSE


