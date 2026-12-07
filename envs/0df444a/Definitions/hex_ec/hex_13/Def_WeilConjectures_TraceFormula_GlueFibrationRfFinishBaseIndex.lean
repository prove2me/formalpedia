-- Prove2me | Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:08.221853+00:00
-- url     : https://prove2.me/theorems/ec134707-551a-5c38-aaf4-f14a9e767831
-- title:
--   Finite Galois subextensions of the algebraic closure of a field, as a cofiltered index category
-- statement:
--   For a field $k$, `finishBase_index k` is the opposite of the category of finite Galois intermediate fields of $\bar k/k$ (Mathlib's `FiniteGaloisIntermediateField`); it is cofiltered (instance `finishBase_index_cofiltered`), and every finite subset of $\bar k$ lies in one of these subfields.
-- source:
--   Auxiliary material of this formalization (field theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite Galois subextensions of the algebraic closure of a field, as a cofiltered index category -/

noncomputable section
open CategoryTheory Opposite
namespace WeilConjectures.TraceFormula.Glue
variable (k : Type) [Field k] [Finite k]

/-- The finite Galois subextensions of the algebraic closure of `k`, as an (opposite) index category. -/
abbrev finishBase_index := (FiniteGaloisIntermediateField k (AlgebraicClosure k))ᵒᵖ

/-- The index category of finite Galois subextensions is cofiltered. -/
instance finishBase_index_cofiltered : IsCofiltered (finishBase_index k) := inferInstance

theorem finishBase_index_covers (s : Finset (AlgebraicClosure k)) :
    ∃ i : finishBase_index k, ∀ x ∈ s, x ∈ i.unop.toIntermediateField := by
  letI : IsGalois k (AlgebraicClosure k) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  letI : Finite (↑s : Set (AlgebraicClosure k)) := s.finite_toSet
  refine ⟨op (FiniteGaloisIntermediateField.adjoin k (↑s : Set (AlgebraicClosure k))), ?_⟩
  intro x hx
  exact FiniteGaloisIntermediateField.subset_adjoin k (↑s : Set (AlgebraicClosure k)) hx
end WeilConjectures.TraceFormula.Glue


