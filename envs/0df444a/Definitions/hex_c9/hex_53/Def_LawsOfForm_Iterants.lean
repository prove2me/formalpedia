-- Prove2me | Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants
-- name    : LawsOfForm_Iterants
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:56:56.807061+00:00
-- url     : https://prove2.me/theorems/c953780e-e2a3-54ea-a396-2b83fa580b61
-- title:
--   Pairs, delay and the matrix representation of iterants
-- statement:
--   A delay exchanges two entries and a polarity changes a sign. The definitions give their composite, a Boolean counterpart, a representation of two-by-two matrices by pairs of iterants, and the two generating matrices.
-- source:
--   L. H. Kauffman, 'Space and Time in Computation and Discrete Physics' (2010), sections 5 and 6. See also section 8.

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace LawsOfForm

/-! Iterants, after L. H. Kauffman, "Space and Time in Computation and Discrete Physics" (2010), sections 5, 6
and 8. An iterant [a, b] is the period of the waveform ...ababab...; iterants combine where they correspond, so
an iterant over a ring is a pair with the pair's own sum and product. -/

/-- The delay: the waveform ...ababab... shifted by one step, D[a, b] = [b, a]. -/
def delay {R : Type} (x : R × R) : R × R := (x.2, x.1)

/-- The polarity σ = [-1, 1]. -/
def polarity (R : Type) [Ring R] : R × R := (-1, 1)

/-- Kauffman's square root of minus one on iterants: i[a, b] = σ D[a, b] = [-b, a]. -/
def iShift {R : Type} [Ring R] (x : R × R) : R × R := polarity R * delay x

/-- The iterant form A + Bη of a 2 by 2 matrix: A = [a, d], B = [b, c] frame the matrix with rows (a, b), (c, d). -/
def iterantMatrix {R : Type} (A B : R × R) : Matrix (Fin 2) (Fin 2) R := !![A.1, B.1; B.2, A.2]

/-- The product of iterant forms, with η η = 1 and η Q = D(Q) η:
(A + Bη)(C + Dη) = (AC + B D(D)) + (AD + B D(C)) η. -/
def iterantMul {R : Type} [Ring R] (P Q : (R × R) × (R × R)) : (R × R) × (R × R) :=
  (P.1 * Q.1 + P.2 * delay Q.2, P.1 * Q.2 + P.2 * delay Q.1)

/-- ε: the polarity as a matrix, negating one component and keeping the order. -/
def epsMat (R : Type) [Ring R] : Matrix (Fin 2) (Fin 2) R := iterantMatrix (polarity R) 0

/-- η: the delay as a matrix, reversing the components. -/
def etaMat (R : Type) [Ring R] : Matrix (Fin 2) (Fin 2) R := iterantMatrix (0 : R × R) 1

/-- On Boolean iterants: turn over the first component (the polarity, read with negation in place of minus). -/
def turnFirst (x : Bool × Bool) : Bool × Bool := (!x.1, x.2)

/-- On Boolean iterants: negation with a delay, Neg D[a, b] = [b', a']. -/
def negDelay (x : Bool × Bool) : Bool × Bool := (!x.2, !x.1)

end LawsOfForm


