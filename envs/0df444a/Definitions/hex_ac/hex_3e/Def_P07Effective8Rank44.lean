-- Prove2me | Definitions.hex_ac.hex_3e.Def_P07Effective8Rank44
-- name    : P07Effective8Rank44
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:23:34.626156+00:00
-- url     : https://prove2.me/theorems/ac3eab2b-53ce-5223-9593-7c4fdc3e4432
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-44 quartic
-- statement:
--   The squarefree monomial basis of an eight-variable square-zero algebra over $\mathbb F_2$, the multiplication matrix for a specified quartic, its complementary dual contraction, and finite certificate data.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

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

namespace P07FullWitness44
abbrev F2 := ZMod 2

def terms : Fin 7 → Nat := ![29, 78, 101, 139, 172, 177, 210]
def outputs (j : Fin 256) : Finset Nat :=
  (({29, 78, 101, 139, 172, 177, 210} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)
def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0
def representatives : Fin 44 → Fin 256 := ![0, 1, 2, 4, 5, 6, 8, 13, 14, 16, 18, 26, 32, 34, 36, 3, 37, 40, 41, 44, 45, 48, 10, 33, 64, 65, 66, 17, 67, 72, 76, 80, 9, 96, 24, 128, 130, 20, 160, 12, 144, 68, 129, 192]
def pivotRows : Fin 44 → Fin 256 := ![29, 79, 31, 143, 215, 183, 109, 223, 191, 94, 119, 127, 61, 63, 246, 175, 247, 250, 251, 254, 255, 126, 187, 111, 93, 237, 243, 95, 239, 249, 253, 252, 219, 235, 125, 157, 231, 159, 238, 189, 222, 245, 207, 221]
def chooseRepresentative (j : Fin 256) : Option (Fin 44) :=
  match j.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 15
  | 4 => some 3
  | 5 => some 4
  | 6 => some 5
  | 8 => some 6
  | 9 => some 32
  | 10 => some 22
  | 12 => some 39
  | 13 => some 7
  | 14 => some 8
  | 16 => some 9
  | 17 => some 27
  | 18 => some 10
  | 19 => some 8
  | 20 => some 37
  | 24 => some 34
  | 26 => some 11
  | 32 => some 12
  | 33 => some 23
  | 34 => some 13
  | 36 => some 14
  | 37 => some 16
  | 40 => some 17
  | 41 => some 18
  | 44 => some 19
  | 45 => some 20
  | 48 => some 21
  | 49 => some 11
  | 52 => some 8
  | 64 => some 24
  | 65 => some 25
  | 66 => some 26
  | 67 => some 28
  | 68 => some 41
  | 70 => some 16
  | 72 => some 29
  | 74 => some 18
  | 76 => some 30
  | 78 => some 20
  | 80 => some 31
  | 81 => some 30
  | 82 => some 19
  | 83 => some 20
  | 84 => some 7
  | 96 => some 33
  | 98 => some 11
  | 100 => some 28
  | 112 => some 18
  | 116 => some 20
  | 128 => some 35
  | 129 => some 42
  | 130 => some 36
  | 136 => some 25
  | 138 => some 28
  | 144 => some 40
  | 145 => some 7
  | 146 => some 16
  | 152 => some 30
  | 154 => some 20
  | 160 => some 38
  | 161 => some 28
  | 162 => some 8
  | 176 => some 19
  | 177 => some 20
  | 192 => some 43
  | 194 => some 7
  | 224 => some 30
  | 226 => some 20
  | _ => none
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))
end P07FullWitness44

open scoped BigOperators

namespace P07Witnesses44

/-- The three monomials of the recorded rank-44 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness44Terms : Finset Nat := {45, 78, 83, 116, 154, 177, 226}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness44Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness44Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness44ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness44Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness44Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness44Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness44Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness44Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness44Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness44Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness44Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness44Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness44Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness44Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses44


