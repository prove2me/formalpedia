-- Prove2me | Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
-- name    : DensityHalesJewett_GrahamRothschild
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:43:10.807248+00:00
-- url     : https://prove2.me/theorems/3f1a7ecd-5902-50e5-a5be-2d48f6f96deb
-- title:
--   Graham Rothschild
-- statement:
--   Definitions and structural lemmas for Graham Rothschild, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
namespace DensityHalesJewett
namespace GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
noncomputable def ofBlocks (a₀ : α) (E : Fin m → Finset ι) (hE : ∀ j, (E j).Nonempty)
    (hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)) : Combinatorics.Subspace (Fin m) α ι where
  idxFun i := if h : ∃ j, i ∈ E j then Sum.inr h.choose else Sum.inl a₀
  proper e := by
    obtain ⟨i, hi⟩ := hE e
    refine ⟨i, ?_⟩
    rw [dif_pos ⟨e, hi⟩]
    apply congrArg Sum.inr
    by_contra hne
    exact Finset.disjoint_left.1 (hEE _ _ hne) (Exists.choose_spec (⟨e, hi⟩ : ∃ j, i ∈ E j)) hi
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}
noncomputable def extend [Nonempty C] (χ : Combinatorics.Line α (Fin n) → C)
    (w : Fin n → Option α) : C :=
  if h : ∃ i, w i = none then χ ⟨w, h⟩ else Classical.arbitrary C
def IsLineBound (k r m N : ℕ) : Prop :=
  ∀ χ : Combinatorics.Line (Fin k) (Fin N) → Fin r,
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin N),
      ∃ c, ∀ l : Combinatorics.Line (Fin k) (Fin m), χ (composeLine V l) = c
noncomputable def bound (alphabet colors dimension : ℕ) : ℕ :=
  sInf {N | ∀ n, N ≤ n → IsLineBound alphabet colors dimension n}
end GrahamRothschild
end DensityHalesJewett


