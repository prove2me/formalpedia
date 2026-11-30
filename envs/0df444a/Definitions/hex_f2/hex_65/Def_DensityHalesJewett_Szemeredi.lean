-- Prove2me | Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
-- name    : DensityHalesJewett_Szemeredi
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:53:27.217136+00:00
-- url     : https://prove2.me/theorems/f265cf8f-ec95-5904-9825-9ee2c70ce404
-- title:
--   Szemeredi
-- statement:
--   Definitions and structural lemmas for Szemeredi, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Szemeredi.lean

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
namespace Combinatorics
@[ext]
structure ArithmeticProgression (α : Type*) [AddMonoid α] (k : ℕ) where
  /-- The initial term of the arithmetic progression. -/
  start : α
  /-- The common difference of the arithmetic progression. -/
  diff : α
  diff_ne_zero : diff ≠ 0
namespace ArithmeticProgression
def term {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (i : Fin k) : α :=
  P.start + (i : ℕ) • P.diff
def IsSubset {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (s : Set α) : Prop :=
  ∀ i, P.term i ∈ s
end ArithmeticProgression
end Combinatorics
namespace DensityHalesJewett
namespace Line
end Line
end DensityHalesJewett
namespace Combinatorics.ArithmeticProgression
noncomputable def densityTheoremBound (k : ℕ) (δ : ℝ) : ℕ :=
  ⌈2 * (k ^ Combinatorics.Line.densityTheoremBound k (δ / 2) : ℕ) / δ⌉₊
end Combinatorics.ArithmeticProgression


