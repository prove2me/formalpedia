-- Prove2me | Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
-- name    : GramFrameMatrixModel
-- status  : Definition
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:49:10.999637+00:00
-- url     : https://prove2.me/theorems/353c2400-b1a4-5539-baf0-082671c21048
-- title:
--   Matrix constraints and orthogonal coordinates
-- statement:
--   A real matrix is a finite array. Its action takes row dot products. The reverse action uses the transpose. Orthogonality requires each action to preserve every pairwise inner product. Positive semidefiniteness requires symmetry and $x^\top A x\ge0$ for all $x$. The matrix constraint requires nonnegative masses summing to one and $\sum_s p_s\langle X_s,x\rangle^2=x^\top A x$ for every test vector $x$.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Sections 1 and 7, pp. 1 and 5

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel

noncomputable section
namespace Gram.MatrixProof
open Finset
variable {I : Type} [Fintype I]
abbrev Mat (I : Type) := I → I → ℝ
def act (U : Mat I) (x : I → ℝ) (i : I) := dot (U i) x
def back (U : Mat I) (x : I → ℝ) (i : I) := ∑ j, x j * U j i
def Orth (U : Mat I) : Prop :=
  (∀ x y, dot (act U x) (act U y) = dot x y) ∧
  (∀ x y, dot (back U x) (back U y) = dot x y)
variable [DecidableEq I]
def bil (A : Mat I) (x y : I → ℝ) := dot x (act A y)
def PSD (A : Mat I) := (∀ i j, A i j = A j i) ∧ ∀ x, 0 ≤ bil A x x
def WithMatrix (A : Mat I) {S : Type} [Fintype S] (p : S → ℝ) (X : S → I → ℝ) :=
  (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧ ∀ x, form 2 p X x = bil A x x
variable {A U : Mat I} {l : I → ℝ} {S : Type} [Fintype S]
end Gram.MatrixProof
namespace Gram.MatrixProof
variable {I : Type} [Fintype I] [DecidableEq I]
end Gram.MatrixProof


