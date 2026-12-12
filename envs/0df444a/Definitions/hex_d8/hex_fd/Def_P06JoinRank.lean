-- Prove2me | Definitions.hex_d8.hex_fd.Def_P06JoinRank
-- name    : P06JoinRank
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:20:26.411418+00:00
-- url     : https://prove2.me/theorems/d8fd68bd-613e-58ba-88a5-71a51b65ef65
-- title:
--   Two-block evaluation matrices of positive bipartite clause families
-- statement:
--   A left vertex has a finite neighborhood of right vertices. A row specifies the zero set $A$ on the left and a column the one set $Y$ on the right. All positive crossing clauses hold exactly when $N(A)\subseteq Y$. A product separates the two blocks if it is a left polynomial times a right polynomial. The product count concerns equality on the Boolean cube, equivalently equality of multilinear representatives.
-- source:
--   P06, exact join rank by distinct union neighborhoods, 12 December 2026, 07:29 UTC.

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.MvPolynomial.Eval

namespace P06JoinRank
open MvPolynomial
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- Each element of the family is a union, counted once regardless of witnesses. -/
def family (N : L → Finset R) : Finset (Finset R) :=
  Finset.univ.image (fun A : Finset L => A.biUnion N)

/-- Rows specify the left variables set to zero, columns the right variables set to one. -/
def join (K : Type) [Field K] (N : L → Finset R) : Matrix (Finset L) (Finset R) K :=
  Matrix.of fun A Y => if A.biUnion N ⊆ Y then 1 else 0

def bits (K : Type) [Field K] (A : Finset L) (i : L) : K := if i ∈ A then 1 else 0

def Products (K : Type) [Field K] (N : L → Finset R) (d : ℕ) : Prop :=
  ∃ (p : Fin d → MvPolynomial L K) (q : Fin d → MvPolynomial R K),
    ∀ A Y, join K N A Y = ∑ i, eval (bits K Aᶜ) (p i) * eval (bits K Y) (q i)
end P06JoinRank


