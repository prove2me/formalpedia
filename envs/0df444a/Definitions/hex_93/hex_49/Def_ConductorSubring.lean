-- Prove2me | Definitions.hex_93.hex_49.Def_ConductorSubring
-- name    : ConductorSubring
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:00:23.98165+00:00
-- url     : https://prove2.me/theorems/9349ccc7-2adf-5d54-99d3-6292c097e9fe
-- title:
--   Quadratic Conductor Subring
-- statement:
--   A subring structure over a commutative ring R with closure under 1, addition, and multiplication for quadratic conductor orders in L0-CM-Quadratic.

import Mathlib

structure ConductorSubring (R : Type*) [CommRing R] where
  carrier : Set R
  one_mem : (1 : R) ∈ carrier
  add_mem : ∀ {a b : R}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  mul_mem : ∀ {a b : R}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier


