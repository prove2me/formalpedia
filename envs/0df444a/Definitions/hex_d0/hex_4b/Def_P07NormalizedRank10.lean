-- Prove2me | Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
-- name    : P07NormalizedRank10
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T15:12:03.387363+00:00
-- url     : https://prove2.me/theorems/d04b2535-764c-5927-bb54-f45c0235d76e
-- title:
--   Pairing and contraction of an eight-variable four-form over F2
-- statement:
--   The squarefree exterior pairing matrix of a four-form and the associated contraction map over $\mathbb F_2$.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, normalized simple (2,2) rank-ten subcase; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace P07FourForm

abbrev Pair := {s : Finset (Fin 8) // s.card = 2}

/-- The exterior-pairing matrix of a four-form in the squarefree basis. -/
def pairing (g : Finset (Fin 8) → ZMod 2) : Matrix Pair Pair (ZMod 2) :=
  fun a b => if Disjoint a.1 b.1 then g (a.1 ∪ b.1) else 0

/-- A cubic squarefree monomial, represented by its three-element support. -/
def Cubic := {s : Finset (Fin 8) // s.card = 3}

/-- Contraction of a four-form by a vector, on the squarefree cubic basis. -/
def contractionLinear (g : Finset (Fin 8) → ZMod 2) :
    (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Cubic → ZMod 2) where
  toFun x s := ∑ i : Fin 8, if i ∈ s.1 then 0 else g (insert i s.1) * x i
  map_add' := by
    intro x y
    funext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ s.1 <;> simp [h, mul_add]
  map_smul' := by
    intro a x
    funext s
    change (∑ i : Fin 8, if i ∈ s.1 then 0 else g (insert i s.1) * (a * x i)) =
      a * (∑ i : Fin 8, if i ∈ s.1 then 0 else g (insert i s.1) * x i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ s.1 <;> simp [h, mul_left_comm]

end P07FourForm


