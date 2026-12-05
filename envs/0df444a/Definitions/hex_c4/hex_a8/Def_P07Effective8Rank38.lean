-- Prove2me | Definitions.hex_c4.hex_a8.Def_P07Effective8Rank38
-- name    : P07Effective8Rank38
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:17:49.868449+00:00
-- url     : https://prove2.me/theorems/c4a8ea24-08ef-522d-9875-68da4385b643
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-38 quartic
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

namespace P07FullWitness38
abbrev F2 := ZMod 2

def terms : Fin 4 → Nat := ![105, 165, 178, 204]
def outputs (j : Fin 256) : Finset Nat :=
  (({105, 165, 178, 204} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)
def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0
def representatives : Fin 38 → Fin 256 := ![0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 16, 17, 18, 5, 19, 20, 22, 24, 32, 34, 35, 48, 49, 50, 51, 64, 65, 66, 68, 69, 72, 33, 73, 80, 128, 130, 144]
def pivotRows : Fin 38 → Fin 256 := ![105, 179, 107, 207, 109, 111, 173, 187, 175, 190, 191, 121, 221, 123, 183, 223, 125, 127, 189, 236, 238, 239, 252, 253, 254, 255, 229, 243, 231, 246, 247, 250, 237, 251, 245, 233, 235, 249]
def chooseRepresentative (j : Fin 256) : Option (Fin 38) :=
  match j.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 3
  | 4 => some 4
  | 5 => some 14
  | 6 => some 5
  | 8 => some 6
  | 9 => some 7
  | 10 => some 8
  | 12 => some 9
  | 13 => some 10
  | 16 => some 11
  | 17 => some 12
  | 18 => some 13
  | 19 => some 15
  | 20 => some 16
  | 22 => some 17
  | 24 => some 18
  | 26 => some 10
  | 32 => some 19
  | 33 => some 32
  | 34 => some 20
  | 35 => some 21
  | 48 => some 22
  | 49 => some 23
  | 50 => some 24
  | 51 => some 25
  | 64 => some 26
  | 65 => some 27
  | 66 => some 28
  | 68 => some 29
  | 69 => some 30
  | 72 => some 31
  | 73 => some 33
  | 74 => some 21
  | 76 => some 24
  | 77 => some 25
  | 80 => some 34
  | 82 => some 30
  | 88 => some 23
  | 90 => some 25
  | 128 => some 35
  | 130 => some 36
  | 132 => some 32
  | 134 => some 21
  | 144 => some 37
  | 146 => some 33
  | 148 => some 23
  | 150 => some 25
  | _ => none
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))
end P07FullWitness38

open scoped BigOperators

namespace P07Witnesses38

/-- The three monomials of the recorded rank-38 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness38Terms : Finset Nat := {51, 77, 90, 150}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness38Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness38Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness38ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness38Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness38Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness38Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness38Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness38Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness38Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness38Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness38Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness38Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness38Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness38Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses38


