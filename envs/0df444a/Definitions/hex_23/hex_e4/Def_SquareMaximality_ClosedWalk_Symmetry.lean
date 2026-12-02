-- Prove2me | Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
-- name    : SquareMaximality_ClosedWalk_Symmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:38:05.2961+00:00
-- url     : https://prove2.me/theorems/23e41bea-a30a-59cd-ad33-51b9fcbf712f
-- title:
--   Symmetry
-- statement:
--   Definitions and structural lemmas for Symmetry, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Symmetry.lean

import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def swapStep : Step → Step
  | .east => .north
  | .west => .south
  | .north => .east
  | .south => .west
@[simp] theorem swapStep_swapStep (d : Step) : swapStep (swapStep d) = d := by
  cases d <;> rfl
@[simp] theorem swapStep_vector (d : Step) :
    (swapStep d).vector = (d.vector.2, d.vector.1) := by
  cases d <;> rfl
def swapWord {n : ℕ} (ω : Word n) : Word n :=
  fun i => swapStep (ω i)
@[simp] theorem swapWord_swapWord {n : ℕ} (ω : Word n) :
    swapWord (swapWord ω) = ω := by
  funext i
  simp [swapWord]
def swapPoint (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1)
theorem stepAt_swapWord {n : ℕ} (ω : Word n) (j : ℕ) :
    stepAt (swapWord ω) j = swapPoint (stepAt ω j) := by
  by_cases hj : j < n
  · simp [stepAt, swapWord, swapPoint, hj]
  · simp [stepAt, swapPoint, hj]
theorem position_swapWord {n : ℕ} (ω : Word n) (t : ℕ) :
    position (swapWord ω) t = swapPoint (position ω t) := by
  apply Prod.ext
  · simp only [position, swapPoint, Prod.fst_sum, Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg Prod.fst (stepAt_swapWord ω j)
  · simp only [position, swapPoint, Prod.fst_sum, Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg Prod.snd (stepAt_swapWord ω j)
theorem total_swapWord {n : ℕ} (ω : Word n) :
    total (swapWord ω) = swapPoint (total ω) := by
  rw [← position_length, ← position_length, position_swapWord]
theorem isClosed_swapWord_iff {n : ℕ} (ω : Word n) :
    IsClosed (swapWord ω) ↔ IsClosed ω := by
  rw [IsClosed, IsClosed, total_swapWord]
  constructor
  · intro h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro h
    rw [h]
    rfl
theorem partialSums_swapWord {n : ℕ} (ω : Word n) :
    partialSums (swapWord ω) = (partialSums ω).image swapPoint := by
  classical
  ext p
  simp only [partialSums, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨position ω t, ⟨t, ht, rfl⟩, (position_swapWord ω t).symm⟩
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, position_swapWord ω t⟩
theorem visitedX_swapWord {n : ℕ} (ω : Word n) :
    visitedX (swapWord ω) = visitedY ω := by
  classical
  ext z
  simp [visitedX, visitedY, partialSums_swapWord, swapPoint]
theorem visitedY_swapWord {n : ℕ} (ω : Word n) :
    visitedY (swapWord ω) = visitedX ω := by
  rw [← visitedX_swapWord (swapWord ω), swapWord_swapWord]
@[simp] theorem spanX_swapWord {n : ℕ} (ω : Word n) :
    spanX (swapWord ω) = spanY ω := by
  simp only [spanX, spanY, visitedX_swapWord]
@[simp] theorem spanY_swapWord {n : ℕ} (ω : Word n) :
    spanY (swapWord ω) = spanX ω := by
  simp only [spanX, spanY, visitedY_swapWord]
def swapClosedWordEquiv (n : ℕ) :
    {ω : Word n // ω ∈ closedWords n} ≃
      {ω : Word n // ω ∈ closedWords n} where
  toFun ω := ⟨swapWord ω.1, by
    rw [mem_closedWords, isClosed_swapWord_iff]
    exact mem_closedWords.mp ω.2⟩
  invFun ω := ⟨swapWord ω.1, by
    rw [mem_closedWords, isClosed_swapWord_iff]
    exact mem_closedWords.mp ω.2⟩
  left_inv ω := Subtype.ext (swapWord_swapWord ω.1)
  right_inv ω := Subtype.ext (swapWord_swapWord ω.1)
end ClosedWalk
end SquareMaximality


