-- Prove2me | Definitions.hex_73.hex_7c.Def_B66P0613
-- name    : B66P0613
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:23:08.832703+00:00
-- url     : https://prove2.me/theorems/737cb1f1-2d01-45c2-b3fe-b71acb18a962
-- title:
--   Simplex parity equations, local cubes, and formal XOR clause indicators
-- statement:
--   The field is ZMod 2. A cube fixes named interface variables. A module is either a coordinate parity row or the sum row; chain prefixes use separate registers for each module. The polynomial identity is over any commutative algebra over ZMod 2.
-- source:
--   Formalized research result, inventory entry P06-13.

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SimplexModules
abbrev K := ZMod 2
abbrev V (r : ℕ) := Fin r → K
abbrev NZ (r : ℕ) := {v : V r // v≠0}
def unit {I : Type} [DecidableEq I] (i : I) : I → K := Pi.single i 1
noncomputable def simplex (r : ℕ) : (NZ r → K) →ₗ[K] V r where
  toFun x := ∑ v, x v • v.1
  map_add' x z := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

def Satisfied {r : ℕ} (v : V r) : Option (Fin r) → Prop
  | some i => v i=0
  | none => (∑ i,v i)=1

structure Cube (r : ℕ) where
  fixed : Finset (NZ r)
  value : NZ r → K

def agrees {r : ℕ} (c : Cube r) (x : NZ r → K) : Prop := ∀ i∈c.fixed,x i=c.value i

def locallyRefutes {r : ℕ} (c : Cube r) : Prop :=
  ∃ modules : Finset (Option (Fin r)), modules ≠ Finset.univ ∧
    ∀ x, agrees c x → ¬ (∀ i∈modules,Satisfied (simplex r x) i)

/-- Indicator of a formal scalar variable taking a specified bit value. -/
def indicator {R : Type*} [CommRing R] (x : R) (b : Bool) : R := if b then x else 1-x

/-- The four width-three forbidden assignments of an XOR gate, using their
multilinear indicator polynomials. -/
def violation {R : Type*} [CommRing R] (x y z : R) : R :=
  indicator x false * indicator y false * indicator z true +
  indicator x false * indicator y true * indicator z false +
  indicator x true * indicator y false * indicator z false +
  indicator x true * indicator y true * indicator z true

/-- Module rows consist of r coordinate rows and their sum. The gate inputs
are formal scaled interface variables, hence a zero coefficient uses 0. -/
def rowCoeff {R : Type*} [CommRing R] {r : ℕ} (v : NZ r) : Option (Fin r) → R
  | some i => if v.1 i=0 then 0 else 1
  | none => if (∑ i,v.1 i)=0 then 0 else 1

def chain {R : Type*} [CommRing R] (x a b : ℕ → R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range m, violation (a j) (b j*x j) (a (j+1))

end SimplexModules


