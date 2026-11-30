-- Prove2me | Definitions.hex_f3.hex_24.Def_B66S0302
-- name    : B66S0302
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:42:33.757788+00:00
-- url     : https://prove2.me/theorems/f3240cc0-79fc-58e0-a2cf-d8574249fad8
-- title:
--   Weighted box quadratic and principal response
-- statement:
--   Finite real coordinate space, positive definite quadratic objective, coordinate boxes, and equality of the weighted total. A principal response is extended by zero off its block.
-- source:
--   Formalized research result, inventory entry S03-02.

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

noncomputable section
open scoped BigOperators

namespace QuadraticBox

abbrev Vec (ι : Type) := ι → ℝ
abbrev Mat (ι : Type) := ι → ι → ℝ

variable {ι : Type} [Fintype ι]

def dot (p q : Vec ι) : ℝ := ∑ i,p i*q i

def mulVec (H : Mat ι) (p : Vec ι) : Vec ι := fun i => ∑ j,H i j*p j

structure Positive (H : Mat ι) : Prop where
  symmetric : ∀ i j,H i j=H j i
  strict : ∀ x : Vec ι,x≠0 → 0<dot x (mulVec H x)

def objective (H : Mat ι) (c x : Vec ι) : ℝ := dot x (mulVec H x)/2+dot c x

def inside (lo hi x : Vec ι) : Prop := ∀ i,lo i≤x i ∧ x i≤hi i

def minimizes (H : Mat ι) (w c lo hi x : Vec ι) : Prop :=
  inside lo hi x ∧ ∀ y : Vec ι, inside lo hi y → dot w y=dot w x →
    objective H c x≤objective H c y

def response (H : Mat ι) (w : Vec ι) (S : Finset ι) (r : Vec ι) : Prop :=
  (∀ i∉S,r i=0) ∧ ∀ i∈S,mulVec H r i=w i

def nonnegativeBlocks (H : Mat ι) (w : Vec ι) : Prop :=
  ∀ S : Finset ι, ∀ r : Vec ι, response H w S r → ∀ i,0≤r i

def monotoneBoxes (H : Mat ι) (w : Vec ι) : Prop :=
  ∀ c lo hi x y : Vec ι, minimizes H w c lo hi x → minimizes H w c lo hi y →
    dot w x≤dot w y → ∀ i,x i≤y i

end QuadraticBox


