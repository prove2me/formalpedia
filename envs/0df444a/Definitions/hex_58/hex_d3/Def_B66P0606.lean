-- Prove2me | Definitions.hex_58.hex_d3.Def_B66P0606
-- name    : B66P0606
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:19:10.949843+00:00
-- url     : https://prove2.me/theorems/58d3f1e7-d6b7-5275-89ff-ba9cd080618b
-- title:
--   Kronecker expansion of a matrix-valued coefficient map
-- statement:
--   The cost is the sum of the products of the two factor ranks; a nonzero row has rank one. The statement concerns the cost of this explicit representation, not the rank of a different flattening.
-- source:
--   Formalized research result, inventory entry P06-06.

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Pi
namespace KroneckerBudget
abbrev F := ZMod 2
abbrev V (k : ℕ) := Fin k → F
abbrev NZ (k : ℕ) := {u : V k // u≠0}
abbrev Mat (I : Type) := Matrix I I F
def dot {k : ℕ} (u x : V k) : F := ∑ i,u i*x i
def assembles {I J : Type} [Fintype J] {k : ℕ} (Q : V k →ₗ[F] Mat I) (u : J → V k) (v : J → Mat I) :=
  ∀ x, Q x = ∑ j,dot (u j) x • v j
noncomputable def budget {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {k : ℕ} (u : J → V k) (v : J → Mat I) : ℕ := by
  classical exact ∑ j, if u j=0 then 0 else (v j).rank
noncomputable def diagMap (k : ℕ) : V k →ₗ[F] Mat (NZ k) where
  toFun x := Matrix.diagonal (fun a => dot a.1 x)
  map_add' x y := by simp [dot,mul_add,Finset.sum_add_distrib,Matrix.diagonal_add]
  map_smul' t x := by
    classical
    ext i j; by_cases h : i=j <;> simp [h,dot,Finset.mul_sum,mul_left_comm]
def e {k : ℕ} (i : Fin k) : V k := Pi.single i 1
def smallU : Fin 3 → V 2 := ![![1,1],![1,0],![0,1]]
def smallW : Fin 3 → Mat (Fin 2) := ![!![1,0;0,0],!![0,0;0,1],!![1,1;1,1]]
def matPair {I : Type} (M N : Mat I) : V 2 →ₗ[F] Mat I where
  toFun x := x 0 • M + x 1 • N
  map_add' x y := by simp [add_smul,add_add_add_comm]
  map_smul' t x := by simp [smul_add,mul_smul]
def small : V 2 →ₗ[F] Mat (Fin 2) := matPair !![1,0;0,1] !![0,1;1,1]
noncomputable def units (k : ℕ) (a : NZ k) : Mat (NZ k) := Matrix.diagonal (Pi.single a 1)
end KroneckerBudget


