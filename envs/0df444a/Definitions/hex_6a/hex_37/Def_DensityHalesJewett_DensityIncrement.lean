-- Prove2me | Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
-- name    : DensityHalesJewett_DensityIncrement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:49:32.785144+00:00
-- url     : https://prove2.me/theorems/6a37ea4e-8ff6-503f-96f4-b5238a7f16b6
-- title:
--   Density Increment
-- statement:
--   Definitions and structural lemmas for Density Increment, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
open scoped BigOperators
namespace DensityHalesJewett
def IncrementBoundSufficient (k d : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ (_ : 2 ≤ k), HasDensityHJ k → 1 ≤ d → 0 < δ → δ ≤ 1 →
    ∃ m, 1 ≤ m ∧
      insensitiveIntersectionDimension k δ ≤ m ∧
      manyLinesBound k m δ ≤ n ∧
      IsInsensitive.intersectionTilingBound k k d
        (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m
lemma exists_eventually_incrementBoundSufficient (k d : ℕ) (δ : ℝ) :
    ∃ N, ∀ n ≥ N, IncrementBoundSufficient k d δ n := by
  let m := max (max 1 (insensitiveIntersectionDimension k δ))
    (IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))))
  refine ⟨manyLinesBound k m δ, ?_⟩
  intro n hn _ _ _ _ _
  refine ⟨m, ?_, ?_, hn, ?_⟩ <;>
    dsimp only [m] <;> omega
noncomputable def incrementBound (k d : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_eventually_incrementBoundSufficient k d δ)
end DensityHalesJewett


