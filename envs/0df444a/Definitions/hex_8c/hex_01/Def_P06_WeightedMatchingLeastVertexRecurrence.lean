-- Prove2me | Definitions.hex_8c.hex_01.Def_P06_WeightedMatchingLeastVertexRecurrence
-- name    : P06_WeightedMatchingLeastVertexRecurrence
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T11:51:51.179154+00:00
-- url     : https://prove2.me/theorems/8c01d8ed-cd39-53e8-8b0f-d1fc69d9ed0e
-- title:
--   Finite matchings on a finite vertex subset
-- statement:
--   A finite matching is represented by a symmetric partial mate function with no fixed matched vertices. MatchingOn S restricts all matched vertices to S. The weighted matching sum assigns a diagonal factor to an unmatched vertex and the two directed edge factors to a matched pair.
-- source:
--   A formalized weighted matching partition and restriction argument for the P06 determinant-matching component; no originality claim.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace P06WeightedMatching

structure FiniteMatching (α : Type) where
  mate : α → Option α
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  mate_ne : ∀ a b, mate a = some b → a ≠ b

def MatchingOn {α : Type} (S : Finset α) :=
  {m : FiniteMatching α // ∀ x, x ∉ S → m.mate x = none}

instance finiteFiniteMatching {α : Type} [Finite α] : Finite (FiniteMatching α) :=
  Finite.of_injective (fun m => m.mate) (by
    intro m n h
    cases m with
    | mk mate hsym hne =>
      cases n with
      | mk mate' hsym' hne' =>
        simp_all)

instance finiteMatchingOn {α : Type} [Finite α] (S : Finset α) :
    Finite (MatchingOn S) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance fintypeFiniteMatching {α : Type} [Finite α] :
    Fintype (FiniteMatching α) := Fintype.ofFinite _

noncomputable instance fintypeMatchingOn {α : Type} [Finite α]
    (S : Finset α) : Fintype (MatchingOn S) := Fintype.ofFinite _

def matchingWeightOn {α R : Type} [Fintype α] [CommMonoid R]
    (diag : α → R) (M : α → α → R) (S : Finset α) (m : MatchingOn S) : R :=
  ∏ x ∈ S, match m.1.mate x with
    | none => diag x
    | some y => M x y

def matchingOnErasePair {α : Type} [DecidableEq α]
    (S : Finset α) (a b : α) := MatchingOn ((S.erase a).erase b)

instance finiteMatchingOnErasePair {α : Type} [Finite α]
    [DecidableEq α] (S : Finset α) (a b : α) :
    Finite (matchingOnErasePair S a b) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance fintypeMatchingOnErasePair {α : Type} [Finite α]
    [DecidableEq α] (S : Finset α) (a b : α) :
    Fintype (matchingOnErasePair S a b) := Fintype.ofFinite _

end P06WeightedMatching


