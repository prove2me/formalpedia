-- Prove2me | Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46
-- name    : P07Effective8Rank46
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:26:50.260153+00:00
-- url     : https://prove2.me/theorems/7dcbbf66-3d40-5891-94ae-28ffff5b10c9
-- title:
--   Square-zero multiplication and dual contraction for an eight-variable rank-46 quartic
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

namespace P07MaxWitness
abbrev F2 := ZMod 2

def terms : Fin 9 → Nat := ![15, 108, 114, 149, 154, 198, 212, 225, 240]
def outputs (j : Fin 256) : Finset Nat :=
  (({15, 108, 114, 149, 154, 198, 212, 225, 240} : Finset Nat).filter fun t => Nat.land j.val t = 0).image
    (fun t => Nat.lor j.val t)
def M : Matrix (Fin 256) (Fin 256) F2 :=
  fun i j => if i.val ∈ outputs j then 1 else 0
def reps : Fin 46 → Fin 256 := ![0, 1, 2, 4, 8, 16, 32, 64, 128, 5, 9, 17, 33, 65, 6, 10, 34, 36, 24, 68, 40, 130, 72, 48, 132, 80, 144, 12, 129, 18, 3, 66, 96, 20, 136, 160, 192, 146, 145, 137, 7, 131, 69, 37, 19, 15]
def rows : Fin 46 → Fin 256 := ![15, 109, 110, 118, 248, 124, 186, 218, 236, 119, 123, 125, 187, 219, 231, 235, 183, 190, 249, 222, 189, 238, 221, 63, 246, 95, 159, 252, 237, 126, 243, 215, 111, 245, 250, 175, 207, 254, 253, 251, 247, 239, 223, 191, 127, 255]
def chooseRepresentative (j : Fin 256) : Option (Fin 46) :=
  match j.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 30
  | 4 => some 3
  | 5 => some 9
  | 6 => some 14
  | 7 => some 40
  | 8 => some 4
  | 9 => some 10
  | 10 => some 15
  | 12 => some 27
  | 15 => some 45
  | 16 => some 5
  | 17 => some 11
  | 18 => some 29
  | 19 => some 44
  | 20 => some 33
  | 22 => some 40
  | 24 => some 18
  | 25 => some 42
  | 26 => some 39
  | 28 => some 38
  | 30 => some 45
  | 32 => some 6
  | 33 => some 12
  | 34 => some 16
  | 35 => some 40
  | 36 => some 17
  | 37 => some 43
  | 40 => some 20
  | 43 => some 45
  | 48 => some 23
  | 49 => some 40
  | 56 => some 37
  | 57 => some 45
  | 64 => some 7
  | 65 => some 13
  | 66 => some 31
  | 68 => some 19
  | 69 => some 42
  | 72 => some 22
  | 74 => some 42
  | 80 => some 25
  | 96 => some 32
  | 97 => some 39
  | 98 => some 40
  | 100 => some 37
  | 101 => some 45
  | 104 => some 38
  | 106 => some 45
  | 112 => some 44
  | 128 => some 8
  | 129 => some 28
  | 130 => some 21
  | 131 => some 41
  | 132 => some 24
  | 133 => some 40
  | 136 => some 34
  | 137 => some 39
  | 140 => some 37
  | 141 => some 45
  | 144 => some 26
  | 145 => some 38
  | 146 => some 37
  | 147 => some 45
  | 160 => some 35
  | 176 => some 43
  | 192 => some 36
  | 208 => some 42
  | 224 => some 41
  | 240 => some 45
  | _ => none
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def classValid (j : Fin 256) : Bool :=
  if outputs j = outputs ⟨11, by decide⟩ then true else
  if outputs j = outputs ⟨13, by decide⟩ then true else
  if outputs j = outputs ⟨14, by decide⟩ then true else
  if outputs j = outputs ⟨41, by decide⟩ then true else
  if outputs j = outputs ⟨42, by decide⟩ then true else
  match chooseRepresentative j with
  | none => decide (outputs j = ∅)
  | some k => decide (outputs j = outputs (reps k))
end P07MaxWitness

open scoped BigOperators

namespace P07Witnesses46

/-- The three monomials of the recorded rank-46 dual four-form, encoded by
bit masks in variable order `0,...,7`. -/
def witness46Terms : Finset Nat := {15, 30, 43, 57, 101, 106, 141, 147, 240}

/-- Contraction by a coefficient vector in `F₂⁸`. The output coordinate `t`
records the coefficient of the squarefree cubic with mask `t`; a term contributes
exactly when adjoining the contracted variable to `t` gives one of the dual
four-form masks. Coordinates not representing cubics are zero. -/
def witness46Contraction (x : Fin 8 → ZMod 2) (t : Fin 256) : ZMod 2 :=
  ∑ i : Fin 8,
    if Nat.testBit t.val i.val = false ∧
        t.val + 2 ^ i.val ∈ witness46Terms then x i else 0

/-- The contraction is packaged as a genuine `F₂`-linear map between the
coefficient spaces, with the output represented by all 256 squarefree masks. -/
def witness46ContractionLinear :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 256 → ZMod 2) :=
  IsLinearMap.mk' (fun x t => witness46Contraction x t)
    ⟨by
      intro x y
      funext t
      simp only [witness46Contraction, Pi.add_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness46Terms then x i + y i else 0) =
            ∑ i : Fin 8,
              ((if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness46Terms then x i else 0) +
                (if Nat.testBit t.val i.val = false ∧
                  t.val + 2 ^ i.val ∈ witness46Terms then y i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness46Terms <;> simp [h]
        _ = _ := Finset.sum_add_distrib
    , by
      intro a x
      funext t
      simp only [witness46Contraction, Pi.smul_apply]
      calc
        (∑ i : Fin 8,
            if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness46Terms then a • x i else 0) =
            ∑ i : Fin 8,
              a • (if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness46Terms then x i else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : Nat.testBit t.val i.val = false ∧
              t.val + 2 ^ i.val ∈ witness46Terms <;> simp [h]
        _ = a • ∑ i : Fin 8,
              if Nat.testBit t.val i.val = false ∧
                t.val + 2 ^ i.val ∈ witness46Terms then x i else 0 := by
          rw [Finset.smul_sum]⟩

end P07Witnesses46


