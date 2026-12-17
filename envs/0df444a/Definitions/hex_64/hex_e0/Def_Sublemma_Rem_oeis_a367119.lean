-- Prove2me | Definitions.hex_64.hex_e0.Def_Sublemma_Rem_oeis_a367119
-- name    : Sublemma_Rem_oeis_a367119
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:02.027522+00:00
-- url     : https://prove2.me/theorems/64e02d29-674a-5642-8333-f153431a4377
-- title:
--   Helpers for oeis:a367119
-- statement:
--   Lean definitions for A367119: edges formed by all chords of a subdivided triangle.
--
--   Source: https://oeis.org/A367119 (offset zero).
-- source:
--   https://oeis.org/A367119 (offset zero).

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Point (n : ℕ) := Fin 3 ⊕ (Fin 3 × Fin n)

def side (n : ℕ) (i : Fin 3) : Finset (Point n) :=
  (Finset.univ.erase i).disjSum ({i} ×ˢ Finset.univ)

def chords (n : ℕ) : Finset (Finset (Point n)) :=
  (Finset.univ.powersetCard 2).filter fun c => ∀ i : Fin 3, ¬ c ⊆ side n i

def crossings (n : ℕ) : Finset (Finset (Point n)) :=
  (Finset.univ.powersetCard 4).filter fun q => ∀ i : Fin 3, (q ∩ side n i).card ≤ 2

def a (n : ℕ) : ℕ :=
  Fintype.card (Point n) + (chords n).card + 2 * (crossings n).card

end Problem


