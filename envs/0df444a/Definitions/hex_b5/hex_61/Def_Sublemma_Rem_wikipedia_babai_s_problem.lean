-- Prove2me | Definitions.hex_b5.hex_61.Def_Sublemma_Rem_wikipedia_babai_s_problem
-- name    : Sublemma_Rem_wikipedia_babai_s_problem
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:46.695011+00:00
-- url     : https://prove2.me/theorems/b561beb9-6862-5a83-b4b7-7a3d57862756
-- title:
--   Helpers for wikipedia:babai-s-problem
-- statement:
--   Lean definitions for Undirected Cayley sets in the cyclic group of order five.
--
--   Source: https://en.wikipedia.org/wiki/Babai%27s_problem
-- source:
--   https://en.wikipedia.org/wiki/Babai%27s_problem

import Mathlib

set_option autoImplicit false

namespace Problem

def symmetric (S : Finset (Fin 5)) : Prop :=
  ∀ x : Fin 5, x ∈ S ↔ -x ∈ S

instance (S : Finset (Fin 5)) : Decidable (symmetric S) := inferInstanceAs
  (Decidable (∀ x : Fin 5, x ∈ S ↔ -x ∈ S))

end Problem


