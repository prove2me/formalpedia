-- Prove2me | Definitions.hex_8e.hex_49.Def_P07Effective8Rank32
-- name    : P07Effective8Rank32
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:12:55.393178+00:00
-- url     : https://prove2.me/theorems/8e495371-b4d4-5d7c-8ce7-f9b12ca5e357
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-32 quartic
-- statement:
--   The squarefree monomial basis of an eight-variable square-zero algebra over $\mathbb F_2$, the multiplication matrix for a specified quartic, its complementary dual contraction, and finite certificate data.
-- source:
--   P07 research event P07:v3:20261205T101030Z:01, explicit rank-32 witness; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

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

namespace P07FullWitness32

abbrev F2 := ZMod 2

/-- Output masks in the squarefree basis for the specified quartic. -/
def outputs (j : Fin 256) : Finset Nat :=
  (({60, 204, 240} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)

def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0

def representatives : Fin 32 → Fin 256 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 35, 64, 65, 66, 67, 128, 129, 130, 131]

def pivotRows : Fin 32 → Fin 256 :=
  ![60, 61, 62, 63, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 220, 221, 222, 223, 236, 237, 238, 239, 124, 125, 126, 127, 188, 189, 190, 191]

def chooseRepresentative (j : Fin 256) : Option (Fin 32) :=
  match j.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 3
  | 4 => some 4
  | 5 => some 5
  | 6 => some 6
  | 7 => some 7
  | 8 => some 8
  | 9 => some 9
  | 10 => some 10
  | 11 => some 11
  | 12 => some 12
  | 13 => some 13
  | 14 => some 14
  | 15 => some 15
  | 16 => some 16
  | 17 => some 17
  | 18 => some 18
  | 19 => some 19
  | 32 => some 20
  | 33 => some 21
  | 34 => some 22
  | 35 => some 23
  | 48 => some 12
  | 49 => some 13
  | 50 => some 14
  | 51 => some 15
  | 64 => some 24
  | 65 => some 25
  | 66 => some 26
  | 67 => some 27
  | 128 => some 28
  | 129 => some 29
  | 130 => some 30
  | 131 => some 31
  | 192 => some 12
  | 193 => some 13
  | 194 => some 14
  | 195 => some 15
  | _ => none

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))

end P07FullWitness32

open scoped BigOperators

namespace P07Witnesses32

/-- The three monomials of the recorded rank-32 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness32Terms : Finset Nat := {15, 51, 195}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness32Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness32Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness32ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness32Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness32Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness32Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness32Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness32Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness32Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness32Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness32Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness32Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness32Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness32Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses32


