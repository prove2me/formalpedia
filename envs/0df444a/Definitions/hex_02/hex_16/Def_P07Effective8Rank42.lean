-- Prove2me | Definitions.hex_02.hex_16.Def_P07Effective8Rank42
-- name    : P07Effective8Rank42
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:21:54.126076+00:00
-- url     : https://prove2.me/theorems/021678ba-e9b9-5b2a-95fd-0a590a91c9b6
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-42 quartic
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

namespace P07FullWitness42
abbrev F2 := ZMod 2

def terms : Fin 5 → Nat := ![57, 92, 99, 150, 202]
def outputs (j : Fin 256) : Finset Nat :=
  (({57, 92, 99, 150, 202} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)
def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0
def representatives : Fin 42 → Fin 256 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 17, 20, 21, 24, 28, 32, 33, 34, 36, 37, 40, 41, 48, 49, 52, 53, 64, 65, 68, 96, 97, 128, 129, 130, 72, 132, 136, 144, 160, 161, 192]
def pivotRows : Fin 42 → Fin 256 := ![57, 93, 59, 95, 61, 207, 63, 107, 159, 111, 115, 219, 119, 223, 123, 127, 124, 183, 126, 238, 239, 190, 191, 250, 251, 254, 255, 121, 215, 125, 246, 247, 185, 221, 187, 222, 189, 235, 243, 252, 253, 249]
def chooseRepresentative (j : Fin 256) : Option (Fin 42) :=
  match j.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 3
  | 4 => some 4
  | 5 => some 5
  | 6 => some 6
  | 8 => some 7
  | 9 => some 8
  | 12 => some 9
  | 16 => some 10
  | 17 => some 11
  | 20 => some 12
  | 21 => some 13
  | 24 => some 14
  | 28 => some 15
  | 32 => some 16
  | 33 => some 17
  | 34 => some 18
  | 35 => some 15
  | 36 => some 19
  | 37 => some 20
  | 40 => some 21
  | 41 => some 22
  | 48 => some 23
  | 49 => some 24
  | 52 => some 25
  | 53 => some 26
  | 64 => some 27
  | 65 => some 28
  | 66 => some 14
  | 68 => some 29
  | 70 => some 15
  | 72 => some 35
  | 73 => some 13
  | 96 => some 30
  | 97 => some 31
  | 104 => some 25
  | 105 => some 26
  | 128 => some 32
  | 129 => some 33
  | 130 => some 34
  | 131 => some 13
  | 132 => some 36
  | 134 => some 22
  | 136 => some 37
  | 140 => some 20
  | 144 => some 38
  | 148 => some 31
  | 152 => some 24
  | 156 => some 26
  | 160 => some 39
  | 161 => some 40
  | 162 => some 25
  | 163 => some 26
  | 192 => some 41
  | 194 => some 24
  | 196 => some 40
  | 198 => some 26
  | _ => none
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))
end P07FullWitness42

open scoped BigOperators

namespace P07Witnesses42

/-- The three monomials of the recorded rank-42 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness42Terms : Finset Nat := {53, 105, 156, 163, 198}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness42Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness42Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness42ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness42Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness42Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness42Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness42Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness42Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness42Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness42Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness42Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness42Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness42Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness42Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses42


