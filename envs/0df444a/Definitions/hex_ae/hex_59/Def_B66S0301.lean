-- Prove2me | Definitions.hex_ae.hex_59.Def_B66S0301
-- name    : B66S0301
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:42:41.520566+00:00
-- url     : https://prove2.me/theorems/ae5934e4-136d-5fb5-99d2-6ac180a05f21
-- title:
--   Spectral band and weighted box quadratic
-- statement:
--   Finite coordinate space, a symmetric positive quadratic form, its Rayleigh bounds, weighted ℓ¹ distance, and box minimizers at fixed weighted mass.
-- source:
--   Formalized research result, inventory entry S03-01.

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic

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

def length (w d : Vec ι) : ℝ := ∑ i,w i*|d i|

def band (H : Mat ι) (a b : ℝ) : Prop :=
  ∀ x : Vec ι,a*dot x x≤dot x (mulVec H x) ∧ dot x (mulVec H x)≤b*dot x x

def constant (a b : ℝ) : ℝ := (a+b)/(2*Real.sqrt (a*b))

def sharpAt (κ : ℝ) : Prop :=
  ∃ (H : Mat (Fin 2)) (w lo hi y : Vec (Fin 2)),
    Positive H ∧ band H 1 κ ∧ (∀ i,0<w i) ∧ (∀ i,lo i<0 ∧ lo i<y i ∧ 0<hi i ∧ y i<hi i) ∧
    minimizes H w 0 lo hi 0 ∧ minimizes H w 0 lo hi y ∧
    0<dot w y ∧ length w y=constant 1 κ*dot w y

end QuadraticBox


