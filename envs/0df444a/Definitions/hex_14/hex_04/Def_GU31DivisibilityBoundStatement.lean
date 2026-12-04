-- Prove2me | Definitions.hex_14.hex_04.Def_GU31DivisibilityBoundStatement
-- name    : GU31DivisibilityBoundStatement
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-03T22:35:57.174087+00:00
-- url     : https://prove2.me/theorems/14048e10-c0a8-5183-b925-57810d3c87a2
-- title:
--   GU(3,1) Divisibility and Non-Ordinary Family Bound Predicate
-- statement:
--   For GU(3,1) divisibility data over a commutative ring R, active non-ordinary family behavior and a positive congruence prime bound imply the divisibility bound.

import Mathlib

/-!
# BSD Track C: Xin Wan GU(3,1) Divisibility Interfaces

Ported target interfaces for `C-GU31-Divisibility`
(`rohanarun/tauceti-bsd-formalization-plan` #17).
-/

namespace BSD.TrackC.GU31Divisibility

structure GU31DivisibilitySpec (W : Type*) [CommRing W] where
  p_adic_l_ideal : Ideal W
  selmer_char_ideal : Ideal W
  non_ordinary_div_holds : Prop

def GU31DivisibilityBoundStatement {W : Type*} [CommRing W]
    (D : GU31DivisibilitySpec W) : Prop :=
  D.non_ordinary_div_holds ∧ D.p_adic_l_ideal ≤ D.selmer_char_ideal

end BSD.TrackC.GU31Divisibility


