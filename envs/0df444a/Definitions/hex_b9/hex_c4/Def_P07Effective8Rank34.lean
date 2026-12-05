-- Prove2me | Definitions.hex_b9.hex_c4.Def_P07Effective8Rank34
-- name    : P07Effective8Rank34
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:14:06.63427+00:00
-- url     : https://prove2.me/theorems/b9c4a9dc-a802-5965-8aeb-b6162eb758b4
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-34 quartic
-- statement:
--   The squarefree monomial basis of an eight-variable square-zero algebra over $\mathbb F_2$, the multiplication matrix for a specified quartic, its complementary dual contraction, and finite certificate data.
-- source:
--   P07 research event P07:v3:20261205T101030Z:01, explicit rank-34 witness; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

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

namespace P07FullWitness34

abbrev F2 := ZMod 2

/-- Output masks in the squarefree basis for the specified quartic. -/
def outputs (j : Fin 256) : Finset Nat :=
  (({51, 204, 240} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)

def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0

def representatives : Fin 34 → Fin 256 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 35, 48, 64, 68, 72, 76, 128, 132, 136, 140, 192]

def pivotRows : Fin 34 → Fin 256 :=
  ![51, 205, 206, 207, 55, 245, 246, 247, 59, 249, 250, 251, 63, 253, 254, 255, 220, 221, 222, 223, 236, 237, 238, 239, 252, 115, 119, 123, 127, 179, 183, 187, 191, 243]

def chooseRepresentative (j : Fin 256) : Option (Fin 34) :=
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
  | 48 => some 24
  | 49 => some 13
  | 50 => some 14
  | 51 => some 15
  | 64 => some 25
  | 68 => some 26
  | 72 => some 27
  | 76 => some 28
  | 128 => some 29
  | 132 => some 30
  | 136 => some 31
  | 140 => some 32
  | 192 => some 33
  | 196 => some 7
  | 200 => some 11
  | 204 => some 15
  | _ => none

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))

end P07FullWitness34

open scoped BigOperators

namespace P07Witnesses34

/-- The three monomials of the recorded rank-34 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness34Terms : Finset Nat := {15, 51, 204}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness34Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness34Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness34ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness34Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness34Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness34Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness34Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness34Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness34Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness34Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness34Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness34Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness34Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness34Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses34


