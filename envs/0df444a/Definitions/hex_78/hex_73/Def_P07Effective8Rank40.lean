-- Prove2me | Definitions.hex_78.hex_73.Def_P07Effective8Rank40
-- name    : P07Effective8Rank40
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:20:26.357054+00:00
-- url     : https://prove2.me/theorems/7873b3de-f808-558b-bc96-c01bda6a7217
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-40 quartic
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

namespace P07FullWitness40
abbrev F2 := ZMod 2

def terms : Fin 5 → Nat := ![15, 114, 156, 169, 228]
def outputs (j : Fin 256) : Finset Nat :=
  (({15, 114, 156, 169, 228} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)
def multiplicationMatrix : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0
def representatives : Fin 40 → Fin 256 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 25, 26, 27, 32, 34, 48, 64, 65, 66, 67, 68, 80, 82, 96, 24, 128, 129, 132, 136, 144, 192]
def pivotRows : Fin 40 → Fin 256 := ![15, 115, 158, 231, 118, 119, 175, 122, 123, 238, 239, 126, 127, 31, 245, 187, 247, 189, 191, 253, 254, 255, 47, 190, 63, 79, 221, 222, 223, 237, 95, 251, 111, 252, 143, 243, 246, 250, 159, 207]
def chooseRepresentative (j : Fin 256) : Option (Fin 40) :=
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
  | 10 => some 9
  | 11 => some 10
  | 12 => some 11
  | 13 => some 12
  | 16 => some 13
  | 17 => some 14
  | 18 => some 15
  | 19 => some 16
  | 20 => some 17
  | 22 => some 18
  | 24 => some 33
  | 25 => some 19
  | 26 => some 20
  | 27 => some 21
  | 32 => some 22
  | 33 => some 17
  | 34 => some 23
  | 35 => some 18
  | 48 => some 24
  | 64 => some 25
  | 65 => some 26
  | 66 => some 27
  | 67 => some 28
  | 68 => some 29
  | 70 => some 10
  | 80 => some 30
  | 82 => some 31
  | 84 => some 19
  | 86 => some 21
  | 96 => some 32
  | 97 => some 19
  | 98 => some 20
  | 99 => some 21
  | 112 => some 12
  | 128 => some 34
  | 129 => some 35
  | 132 => some 36
  | 133 => some 16
  | 136 => some 37
  | 137 => some 31
  | 140 => some 20
  | 141 => some 21
  | 144 => some 38
  | 160 => some 6
  | 176 => some 18
  | 192 => some 39
  | 208 => some 28
  | 224 => some 10
  | 240 => some 21
  | _ => none
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def classValid (j : Fin 256) : Bool :=
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (representatives k))
end P07FullWitness40

open scoped BigOperators

namespace P07Witnesses40

/-- The three monomials of the recorded rank-40 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness40Terms : Finset Nat := {27, 86, 99, 141, 240}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness40Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness40Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness40ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness40Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness40Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness40Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness40Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness40Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness40Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness40Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness40Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness40Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness40Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness40Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses40


