-- Prove2me | Definitions.hex_9d.hex_35.Def_Sublemma_Rem_mo_442447
-- name    : Sublemma_Rem_mo_442447
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:00.295304+00:00
-- url     : https://prove2.me/theorems/9d359a74-112d-5067-851e-02a321709907
-- title:
--   Helpers for mo:442447
-- statement:
--   Lean definitions for A strict variant of the Dedekind-MacNeille completion of the 4-element Boolean algebra.
--
--   Source: https://mathoverflow.net/questions/442447
-- source:
--   https://mathoverflow.net/questions/442447

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The 4-element Boolean algebra 2^2, as the subsets of a 2-element set under inclusion. -/
abbrev P := Finset (Fin 2)

/-- All strict upper bounds of X. -/
def upS (X : Finset P) : Finset P := Finset.univ.filter (fun u => ∀ x ∈ X, x ⊂ u)

/-- All strict lower bounds of Y. -/
def downS (Y : Finset P) : Finset P := Finset.univ.filter (fun l => ∀ y ∈ Y, l ⊂ y)

/-- I is a lower subset of P. -/
def IsLower (I : Finset P) : Prop := ∀ x ∈ I, ∀ y : P, y ⊆ x → y ∈ I

instance (I : Finset P) : Decidable (IsLower I) := by unfold IsLower; infer_instance

/-- P-bar: the nonempty lower subsets I with I = (I^Up)^Down. -/
def Pbar : Finset (Finset P) :=
  Finset.univ.filter (fun I => I.Nonempty ∧ IsLower I ∧ downS (upS I) = I)

end Problem


