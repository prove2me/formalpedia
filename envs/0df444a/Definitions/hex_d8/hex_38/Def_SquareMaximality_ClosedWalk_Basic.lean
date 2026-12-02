-- Prove2me | Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
-- name    : SquareMaximality_ClosedWalk_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:17:48.345212+00:00
-- url     : https://prove2.me/theorems/d83802d0-c443-526d-9a7b-982294dbffce
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Basic.lean

import Mathlib
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
inductive Step
  | east
  | west
  | north
  | south
  deriving DecidableEq, Repr
instance : Fintype Step := ⟨{.east, .west, .north, .south}, by rintro (_ | _ | _ | _) <;> decide⟩
def Step.vector : Step → ℤ × ℤ
  | .east => (1, 0)
  | .west => (-1, 0)
  | .north => (0, 1)
  | .south => (0, -1)
@[simp] theorem Step.vector_east : Step.east.vector = (1, 0) := rfl
@[simp] theorem Step.vector_west : Step.west.vector = (-1, 0) := rfl
@[simp] theorem Step.vector_north : Step.north.vector = (0, 1) := rfl
@[simp] theorem Step.vector_south : Step.south.vector = (0, -1) := rfl
abbrev Word (n : ℕ) := Fin n → Step
def total {n : ℕ} (ω : Word n) : ℤ × ℤ :=
  ∑ i, (ω i).vector
def IsClosed {n : ℕ} (ω : Word n) : Prop := total ω = (0, 0)
instance {n : ℕ} (ω : Word n) : Decidable (IsClosed ω) :=
  inferInstanceAs (Decidable (total ω = (0, 0)))
def stepAt {n : ℕ} (ω : Word n) (j : ℕ) : ℤ × ℤ :=
  if h : j < n then (ω ⟨j, h⟩).vector else (0, 0)
def position {n : ℕ} (ω : Word n) (t : ℕ) : ℤ × ℤ :=
  ∑ j ∈ Finset.range t, stepAt ω j
def partialSums {n : ℕ} (ω : Word n) : Finset (ℤ × ℤ) :=
  (Finset.range (n + 1)).image (position ω)
@[simp] theorem position_zero {n : ℕ} (ω : Word n) : position ω 0 = (0, 0) := by
  apply Prod.ext <;> simp [position]
@[simp] theorem position_length {n : ℕ} (ω : Word n) : position ω n = total ω := by
  rw [position, total]
  calc
    (∑ j ∈ Finset.range n, stepAt ω j) =
        ∑ i : Fin n, if h : i.1 < n then (ω ⟨i.1, h⟩).vector else (0, 0) :=
      (Fin.sum_univ_eq_sum_range
        (fun j => if h : j < n then (ω ⟨j, h⟩).vector else (0, 0)) n).symm
    _ = ∑ i, (ω i).vector := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [i.2, dite_true]
theorem partialSums_nonempty {n : ℕ} (ω : Word n) : (partialSums ω).Nonempty := by
  refine ⟨position ω 0, Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
  simp
@[simp] theorem zero_mem_partialSums {n : ℕ} (ω : Word n) :
    (0, 0) ∈ partialSums ω := by
  rw [← position_zero ω]
  exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
def visitedX {n : ℕ} (ω : Word n) : Finset ℤ :=
  (partialSums ω).image Prod.fst
def visitedY {n : ℕ} (ω : Word n) : Finset ℤ :=
  (partialSums ω).image Prod.snd
theorem visitedX_nonempty {n : ℕ} (ω : Word n) : (visitedX ω).Nonempty :=
  (partialSums_nonempty ω).image _
theorem visitedY_nonempty {n : ℕ} (ω : Word n) : (visitedY ω).Nonempty :=
  (partialSums_nonempty ω).image _
@[simp] theorem zero_mem_visitedX {n : ℕ} (ω : Word n) : 0 ∈ visitedX ω := by
  exact Finset.mem_image.mpr ⟨(0, 0), zero_mem_partialSums ω, rfl⟩
@[simp] theorem zero_mem_visitedY {n : ℕ} (ω : Word n) : 0 ∈ visitedY ω := by
  exact Finset.mem_image.mpr ⟨(0, 0), zero_mem_partialSums ω, rfl⟩
def spanX {n : ℕ} (ω : Word n) : ℕ :=
  Int.toNat ((visitedX ω).max' (visitedX_nonempty ω) -
    (visitedX ω).min' (visitedX_nonempty ω))
def spanY {n : ℕ} (ω : Word n) : ℕ :=
  Int.toNat ((visitedY ω).max' (visitedY_nonempty ω) -
    (visitedY ω).min' (visitedY_nonempty ω))
def closedWords (n : ℕ) : Finset (Word n) :=
  Finset.univ.filter IsClosed
def closedWordCount (n : ℕ) : ℕ := (closedWords n).card
@[simp] theorem mem_closedWords {n : ℕ} {ω : Word n} :
    ω ∈ closedWords n ↔ IsClosed ω := by
  simp [closedWords]
def stepSignEquiv : Step ≃ Bool × Bool where
  toFun
    | .east => (true, true)
    | .west => (false, false)
    | .north => (true, false)
    | .south => (false, true)
  invFun
    | (true, true) => .east
    | (false, false) => .west
    | (true, false) => .north
    | (false, true) => .south
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨a, b⟩; cases a <;> cases b <;> rfl
def firstSignSet {n : ℕ} (ω : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (stepSignEquiv (ω i)).1
def secondSignSet {n : ℕ} (ω : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (stepSignEquiv (ω i)).2
@[simp] theorem mem_firstSignSet {n : ℕ} {ω : Word n} {i : Fin n} :
    i ∈ firstSignSet ω ↔ (stepSignEquiv (ω i)).1 := by
  simp [firstSignSet]
@[simp] theorem mem_secondSignSet {n : ℕ} {ω : Word n} {i : Fin n} :
    i ∈ secondSignSet ω ↔ (stepSignEquiv (ω i)).2 := by
  simp [secondSignSet]
def wordOfSignSets {n : ℕ} (s : Finset (Fin n) × Finset (Fin n)) : Word n :=
  fun i => stepSignEquiv.symm (i ∈ s.1, i ∈ s.2)
def wordEquivSignSets (n : ℕ) : Word n ≃ Finset (Fin n) × Finset (Fin n) where
  toFun ω := (firstSignSet ω, secondSignSet ω)
  invFun := wordOfSignSets
  left_inv ω := by
    funext i
    apply stepSignEquiv.injective
    simp [wordOfSignSets]
  right_inv s := by
    ext i <;> simp [wordOfSignSets]
end ClosedWalk
end SquareMaximality


