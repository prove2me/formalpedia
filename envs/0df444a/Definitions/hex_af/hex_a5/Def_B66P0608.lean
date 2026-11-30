-- Prove2me | Definitions.hex_af.hex_a5.Def_B66P0608
-- name    : B66P0608
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:21:05.096515+00:00
-- url     : https://prove2.me/theorems/afa56526-e7f5-5083-8dd0-4ac5d5e860f6
-- title:
--   Binary affine maps and falsifying cylinders
-- statement:
--   A clause excludes one assignment on its own coordinate set. Exact representations use no auxiliary variables. A surjection onto r coordinates represents a rank-r system after choosing a row basis.
-- source:
--   Formalized research result, inventory entry P06-08.

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
namespace AffineClauseCount
abbrev K := ZMod 2
abbrev V (r : ℕ) := Fin r → K
def unit {I : Type} [DecidableEq I] (i : I) : I → K := Pi.single i 1
abbrev NZ (r : ℕ) := {v : V r // v≠0}
noncomputable def simplex (r : ℕ) : (NZ r → K) →ₗ[K] V r where
  toFun x := ∑ v, x v • v.1
  map_add' x z := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]
structure Clause (I : Type) where
  scope : Finset I
  falsifying : I → K
def rejects {I : Type} (c : Clause I) (x : I → K) := ∀ i∈c.scope,x i=c.falsifying i
def exactCNF {I J : Type} {r : ℕ} (A : (I → K) →ₗ[K] V r) (b : V r) (C : J → Clause I) :=
  ∀ x, A x=b ↔ ∀ j, ¬rejects (C j) x
noncomputable def rowWeight {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} (A : (I → K) →ₗ[K] V r) (L : V r →ₗ[K] K) := by
  classical exact (Finset.univ.filter fun i => L (A (unit i)) ≠ 0).card
end AffineClauseCount


