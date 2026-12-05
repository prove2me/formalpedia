-- Prove2me | Definitions.hex_01.hex_e6.Def_P07Effective8Rank36
-- name    : P07Effective8Rank36
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:16:06.073347+00:00
-- url     : https://prove2.me/theorems/01e6cebd-8866-509e-af45-e0d0b8d85a98
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-36 quartic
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

namespace P07FullWitness36
abbrev F2 := ZMod 2

def terms : Fin 4 → Nat := ![27, 39, 177, 232]
def outputs (j : Fin 256) : Finset Nat :=
  (({27, 39, 177, 232} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)
def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0
def representatives : Fin 36 → Fin 256 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 32, 64, 66, 68, 70, 72, 17, 80, 88, 96, 128, 132, 136, 144, 192, 196]
def pivotRows : Fin 36 → Fin 256 := ![27, 233, 179, 235, 31, 237, 238, 239, 47, 187, 189, 191, 55, 250, 251, 252, 253, 254, 255, 63, 59, 91, 243, 95, 247, 111, 249, 119, 127, 123, 155, 159, 175, 183, 219, 223]
def chooseRepresentative (j : Fin 256) : Option (Fin 36) :=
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
  | 10 => some 9
  | 12 => some 10
  | 14 => some 11
  | 16 => some 12
  | 17 => some 26
  | 18 => some 13
  | 19 => some 14
  | 20 => some 15
  | 21 => some 16
  | 22 => some 17
  | 23 => some 18
  | 24 => some 19
  | 32 => some 20
  | 36 => some 19
  | 64 => some 21
  | 66 => some 22
  | 68 => some 23
  | 70 => some 24
  | 72 => some 25
  | 74 => some 14
  | 76 => some 16
  | 78 => some 18
  | 80 => some 27
  | 88 => some 28
  | 96 => some 29
  | 100 => some 28
  | 128 => some 30
  | 132 => some 31
  | 136 => some 32
  | 144 => some 33
  | 152 => some 11
  | 160 => some 9
  | 164 => some 11
  | 192 => some 34
  | 196 => some 35
  | 200 => some 7
  | 208 => some 24
  | 216 => some 18
  | 224 => some 14
  | 228 => some 18
  | _ => none
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))
end P07FullWitness36

open scoped BigOperators

namespace P07Witnesses36

/-- The three monomials of the recorded rank-36 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness36Terms : Finset Nat := {23, 78, 216, 228}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness36Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness36Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness36ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness36Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness36Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness36Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness36Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness36Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness36Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness36Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness36Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness36Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness36Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness36Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses36


