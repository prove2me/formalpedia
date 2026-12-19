-- Prove2me | Definitions.hex_ea.hex_79.Def_radicalDM
-- name    : radicalDM
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T10:05:56.656758+00:00
-- url     : https://prove2.me/theorems/ea79dd46-82d1-57fc-83b3-66fa8b785efc
-- title:
--   Radical rad(n) of a natural number (current environment)
-- statement:
--   The radical of a natural number n, i.e. the product of the distinct primes dividing n. Published in the current (0df444a) Mathlib environment so that cards living in that environment can use the same radical notation as the abc mission (definition card d6ab65a0 supplies the identical definition in the older c5ea003 environment).
-- source:
--   Michel Waldschmidt, Lecture on the abc conjecture, Springer Proc. Math. Stat. 98 (2015), 211-230, Section 1; mirrors Prove2.me definition card d6ab65a0 (radicalDM, c5ea003).

import Mathlib

open scoped BigOperators

noncomputable def radicalDM (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p


