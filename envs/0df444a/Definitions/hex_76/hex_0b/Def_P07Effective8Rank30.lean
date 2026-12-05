-- Prove2me | Definitions.hex_76.hex_0b.Def_P07Effective8Rank30
-- name    : P07Effective8Rank30
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T14:45:38.090774+00:00
-- url     : https://prove2.me/theorems/760b85f8-9b7e-5f77-9ba3-66c761bc3883
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable quartic
-- statement:
--   The squarefree monomial basis of an eight-variable square-zero algebra over $\mathbb F_2$, the multiplication matrix for a specified quartic, its complementary dual contraction, and finite certificate data.
-- source:
--   P07 research event P07:v3:20261205T101030Z:01, explicit rank-30 witness; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

namespace P07FullWitness

abbrev F2 := ZMod 2

/-- For a squarefree input monomial, the output masks of multiplication by
    the quartic with masks 23, 232, 240 in the eight-variable square-zero
    algebra. A product vanishes exactly when the input and term overlap. -/
def outputs (j : Fin 256) : Finset Nat :=
  (({23, 232, 240} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)

/-- Matrix of this quartic multiplication in the 256 squarefree monomial basis.
    For disjoint input and term masks, distinct terms give distinct outputs. -/
def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0

def representatives : Fin 30 → Fin 256 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    32, 40, 64, 72, 96, 104, 128, 136, 160, 168, 192, 200, 224]

def pivotRows : Fin 30 → Fin 256 :=
  ![240, 241, 242, 243, 244, 245, 246, 239, 31, 249, 250, 251, 252, 253,
    254, 255, 248, 55, 63, 87, 95, 119, 127, 151, 159, 183, 191, 215, 223, 247]

def chooseRepresentative (j : Fin 256) : Option (Fin 30) :=
  if h : j.val < 17 then some ⟨j.val, lt_trans h (by decide : 17 < 30)⟩
  else match j.val with
    | 17 => some 9 | 18 => some 10 | 19 => some 11 | 20 => some 12
    | 21 => some 13 | 22 => some 14 | 23 => some 15 | 232 => some 15
    | 32 => some 17 | 40 => some 18 | 64 => some 19 | 72 => some 20
    | 96 => some 21 | 104 => some 22 | 128 => some 23 | 136 => some 24
    | 160 => some 25 | 168 => some 26 | 192 => some 27 | 200 => some 28
    | 224 => some 29 | _ => none

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))

end P07FullWitness

open scoped BigOperators

namespace P07Witnesses

/-- The three monomials of the recorded rank-30 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness30Terms : Finset Nat := {15, 23, 232}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness30Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness30Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness30ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness30Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness30Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness30Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness30Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness30Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness30Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness30Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness30Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness30Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness30Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness30Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses


