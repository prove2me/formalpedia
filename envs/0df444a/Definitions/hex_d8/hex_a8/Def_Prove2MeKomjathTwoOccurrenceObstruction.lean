-- Prove2me | Definitions.hex_d8.hex_a8.Def_Prove2MeKomjathTwoOccurrenceObstruction
-- name    : Prove2MeKomjathTwoOccurrenceObstruction
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:15.16115+00:00
-- url     : https://prove2.me/theorems/d8a80143-58fb-511f-a134-9ad5149cb2b1
-- title:
--   A closed almost-disjoint obstruction to two points of each color per edge — definitions
-- statement:
--   A subset is identified with its binary characteristic sequence. The ambient topology is the subspace of infinite characteristic supports inside the product of discrete binary spaces. An ordinary proper coloring supplies each color at least once. The stronger condition asks for two distinct vertices of each color.
-- source:
--   Komjáth’s Property B question, the distinct two-occurrence strengthening, https://www.erdosproblems.com/602

import Mathlib

namespace Prove2MeKomjathTwoOccurrenceObstruction

def support (x : ℕ → Bool) : Set ℕ := {i | x i=true}

abbrev InfiniteSetCode := {x : ℕ → Bool // (support x).Infinite}

def ClosedOnInfinite (F : Set (Set ℕ)) : Prop :=
  IsClosed {x : InfiniteSetCode | support x.val ∈ F}

end Prove2MeKomjathTwoOccurrenceObstruction


