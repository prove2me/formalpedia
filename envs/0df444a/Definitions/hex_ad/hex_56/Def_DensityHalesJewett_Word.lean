-- Prove2me | Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
-- name    : DensityHalesJewett_Word
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:40:51.275116+00:00
-- url     : https://prove2.me/theorems/ad566f49-0f75-57f0-b2ac-0faad9a6fdd1
-- title:
--   Word
-- statement:
--   Definitions and structural lemmas for Word, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Word.lean

module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open scoped BigOperators
namespace DensityHalesJewett
def fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) (x : ι → α) : Finset (κ → α) :=
  Finset.univ.filter fun y ↦ Sum.elim x y ∈ A
end DensityHalesJewett


