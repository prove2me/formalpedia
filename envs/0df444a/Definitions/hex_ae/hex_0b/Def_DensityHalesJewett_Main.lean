-- Prove2me | Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
-- name    : DensityHalesJewett_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:51:06.849011+00:00
-- url     : https://prove2.me/theorems/ae0bfd6b-e990-5ad1-8282-200482df994b
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
namespace DensityHalesJewett
def binarySupport {ι : Type*} [Fintype ι] (w : ι → Fin 2) : Finset ι :=
  Finset.univ.filter fun i ↦ w i = 1
def prefixCoordinateEquiv {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
def prefixCoordinateWord {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (x : Fin m → α) (y : Fin (n - m) → α) : Fin n → α :=
  Sum.elim x y ∘ (prefixCoordinateEquiv hmn).symm
def prefixCoordinateSubspace {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) : Combinatorics.Subspace (Fin m) α (Fin n) where
  idxFun i := ((prefixCoordinateEquiv hmn).symm i).elim Sum.inr (Sum.inl ∘ y)
  proper e := by
    refine ⟨prefixCoordinateEquiv hmn (Sum.inl e), ?_⟩
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
end DensityHalesJewett
namespace Combinatorics.Line
noncomputable def densityTheoremBound (k : ℕ) (δ : ℝ) : ℕ :=
  if 2 ≤ k then DensityHalesJewett.Subspace.densityOneBound k δ else 1
end Combinatorics.Line


