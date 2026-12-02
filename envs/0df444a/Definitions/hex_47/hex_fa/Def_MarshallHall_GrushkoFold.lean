-- Prove2me | Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
-- name    : MarshallHall_GrushkoFold
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:09:07.524288+00:00
-- url     : https://prove2.me/theorems/47fac383-17dc-574d-84ab-fa24a219fd93
-- title:
--   Grushko Fold
-- statement:
--   Definitions and structural lemmas for Grushko Fold, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
def sameBinaryFactor (a b : Sum G H) : Bool :=
  decide (binarySumIndex (G := G) (H := H) a =
    binarySumIndex (G := G) (H := H) b)
def binaryRuns (u : List (Sum G H)) : List (List (Sum G H)) :=
  u.splitBy (sameBinaryFactor (G := G) (H := H))
def binaryRunTag (v : List (Sum G H)) (hv : v ≠ []) : Sum G H :=
  match h : v.head hv with
  | Sum.inl _ => Sum.inl (Monoid.Coprod.fst (factorWordProd v))
  | Sum.inr _ => Sum.inr (Monoid.Coprod.snd (factorWordProd v))
def binaryRunTag' (v : List (Sum G H)) : Sum G H :=
  if hv : v = [] then Sum.inl 1 else binaryRunTag v hv
def binaryRunTags (u : List (Sum G H)) : List (Sum G H) :=
  (binaryRuns (G := G) (H := H) u).map binaryRunTag'
end GeneralGrushko
end MarshallHall


