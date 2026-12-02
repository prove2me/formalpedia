-- Prove2me | Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
-- name    : SurrealSumMission_SurrealLike
-- status  : Definition
-- author  : @opfromthestart
-- created : 2026-12-01T20:05:39.028499+00:00
-- url     : https://prove2.me/theorems/6fd6b42d-518f-5758-a924-994da2bfa836
-- title:
--   Conway cut and option data on an ordered field
-- statement:
--   An ordered field with a simplest-number cut operation, a simplicity rank, Conway left/right option types and maps, the three cut axioms, and strict rank decrease along options.
-- source:
--   Conway, On Numbers and Games, ch. 2; Gonshor, An Introduction to the Theory of Surreal Numbers, Thm 2.1.

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.SetTheory.Ordinal.Basic

/-- A Conway-style cut construction on an ordered field, together with the
left/right option data of each element: the fragment of the surreals needed to
build simplest numbers and to evaluate genetic functions as in the paper. -/
class SurrealSumMission_SurrealLike (F : Type*) extends Field F, LinearOrder F,
    IsStrictOrderedRing F where
  /-- The simplest number strictly between two sets `L < R`. -/
  cut : Set F → Set F → F
  /-- Simplicity rank (birthday). -/
  rank : F → Ordinal.{0}
  /-- The type of left options of an element. -/
  left : F → Type
  /-- The type of right options of an element. -/
  right : F → Type
  /-- The left options of an element. -/
  leftm : ∀ x : F, left x → F
  /-- The right options of an element. -/
  rightm : ∀ x : F, right x → F
  /-- The constructed number lies strictly between `L` and `R`. -/
  cut_between : ∀ {L R : Set F}, (∀ l ∈ L, ∀ r ∈ R, l < r) →
      (∀ l ∈ L, l < cut L R) ∧ (∀ r ∈ R, cut L R < r)
  /-- It has minimal rank among all numbers between `L` and `R`. -/
  cut_min_rank : ∀ {L R : Set F} {x : F}, (∀ l ∈ L, ∀ r ∈ R, l < r) →
      (∀ l ∈ L, l < x) → (∀ r ∈ R, x < r) → rank (cut L R) ≤ rank x
  /-- At minimal rank, the number between `L` and `R` is unique. -/
  cut_unique : ∀ {L R : Set F} {x : F}, (∀ l ∈ L, ∀ r ∈ R, l < r) →
      (∀ l ∈ L, l < x) → (∀ r ∈ R, x < r) →
      rank x = rank (cut L R) → x = cut L R
  /-- Left options have strictly smaller rank. -/
  rank_leftm_lt : ∀ (x : F) (i : left x), rank (leftm x i) < rank x
  /-- Right options have strictly smaller rank. -/
  rank_rightm_lt : ∀ (x : F) (i : right x), rank (rightm x i) < rank x


