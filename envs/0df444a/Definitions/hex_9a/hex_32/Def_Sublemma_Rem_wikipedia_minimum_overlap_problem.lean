-- Prove2me | Definitions.hex_9a.hex_32.Def_Sublemma_Rem_wikipedia_minimum_overlap_problem
-- name    : Sublemma_Rem_wikipedia_minimum_overlap_problem
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:49.105665+00:00
-- url     : https://prove2.me/theorems/9a324a73-db2a-5ca5-9de9-47749c2117c9
-- title:
--   Helpers for wikipedia:minimum-overlap-problem
-- statement:
--   Lean definitions for Minimum overlap for two sets of size four.
--
--   Source: https://en.wikipedia.org/wiki/Minimum_overlap_problem
-- source:
--   https://en.wikipedia.org/wiki/Minimum_overlap_problem

import Mathlib

set_option autoImplicit false

namespace Problem

def overlap (A : Finset (Fin 8)) (k : Fin 15) : ℕ :=
  ((A ×ˢ (Finset.univ \ A)).filter fun p =>
    (p.1.val : ℤ) - (p.2.val : ℤ) + 7 = k.val).card

def halves : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 8)).powersetCard 4

end Problem


