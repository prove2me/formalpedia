-- Prove2me | Definitions.hex_f7.hex_0d.Def_Tile_Negative_Counting
-- name    : Tile_Negative_Counting
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:59:55.015+00:00
-- url     : https://prove2.me/theorems/f70d5bc0-0adf-498d-aa43-559771f555d9
-- title:
--   Tile.Negative.Counting
-- statement:
--   Dimension-correct flat-arm movie counting.
--
--   Definition layer of module `Tile.Negative.Counting` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/Counting.lean

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Tile

namespace Negative

/-- Number of macroblocks in the transverse face-neighborhood cross. -/
def transverseCrossBlocks (dimension : ℕ) : ℕ :=
  1 + 2 * (dimension - 1)

/-- Safe number of oriented physical owner-face slots across one flat arm
cut at positive scale `m`. -/
def flatArmSlotCapacity (dimension scale : ℕ) : ℕ :=
  2 * transverseCrossBlocks dimension * scale ^ (dimension - 1)

/-- Glue assignment plus a total slot ordering.  Empty slots carry `none`;
the permutation over all slots overcounts shorter movies and therefore yields
the paper's convenient factorial bound. -/
structure FlatMovieCode (slots : ℕ) (Label : Type*) where
  labels : Fin slots → Option Label
  order : Equiv.Perm (Fin slots)

/-- Conservative code retaining possible simultaneous-batch delimiters. -/
structure BatchedMovieCode (slots : ℕ) (Label : Type*) where
  labels : Fin slots → Option Label
  order : Equiv.Perm (Fin slots)
  delimiter : Fin slots → Bool

/-- A simpler proof-oriented overapproximation: each chronological position
stores either no event or one `(slot, glue)` pair.  It is larger than the
factorial code but has a transparent injective padding map, which is useful
for connecting real movies to pigeonhole without trusting a serializer. -/
abbrev PaddedFlatMovieCode (slots : ℕ) (Label : Type*) :=
  Fin slots → Option (Fin slots × Label)

def flatMovieCodeEquiv (slots : ℕ) (Label : Type*) :
    FlatMovieCode slots Label ≃
      (Fin slots → Option Label) × Equiv.Perm (Fin slots) where
  toFun code := (code.labels, code.order)
  invFun data := ⟨data.1, data.2⟩
  left_inv code := by cases code; rfl
  right_inv data := by cases data; rfl

def batchedMovieCodeEquiv (slots : ℕ) (Label : Type*) :
    BatchedMovieCode slots Label ≃
      ((Fin slots → Option Label) × Equiv.Perm (Fin slots)) ×
        (Fin slots → Bool) where
  toFun code := ((code.labels, code.order), code.delimiter)
  invFun data := ⟨data.1.1, data.1.2, data.2⟩
  left_inv code := by cases code; rfl
  right_inv data := by cases data; rfl

noncomputable instance flatMovieCodeFintype (slots : ℕ) (Label : Type*)
    [Fintype Label] [DecidableEq Label] : Fintype (FlatMovieCode slots Label) :=
  Fintype.ofEquiv
    ((Fin slots → Option Label) × Equiv.Perm (Fin slots))
    (flatMovieCodeEquiv slots Label).symm

noncomputable instance batchedMovieCodeFintype (slots : ℕ) (Label : Type*)
    [Fintype Label] [DecidableEq Label] : Fintype (BatchedMovieCode slots Label) :=
  Fintype.ofEquiv
    (((Fin slots → Option Label) × Equiv.Perm (Fin slots)) ×
      (Fin slots → Bool))
    (batchedMovieCodeEquiv slots Label).symm

/-- Pad a chronological event list with `none` after its last entry. -/
def padMovieEntries {slots : ℕ} {Label : Type*}
    (entries : List (Fin slots × Label)) : PaddedFlatMovieCode slots Label :=
  fun index => entries[index]?

end Negative

end Tile


