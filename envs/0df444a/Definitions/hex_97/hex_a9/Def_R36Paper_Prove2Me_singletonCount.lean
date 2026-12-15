-- Prove2me | Definitions.hex_97.hex_a9.Def_R36Paper_Prove2Me_singletonCount
-- name    : R36Paper_Prove2Me_singletonCount
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-15T12:44:27.626611+00:00
-- url     : https://prove2.me/theorems/97a995d0-5f9c-515b-bc0a-44cd6ac2cb86
-- title:
--   Number of singleton label incidences
-- statement:
--   For nonnegative integer label sizes p and q, define the singleton count to be the sum of the two indicators p = 1 and q = 1. It counts incidences, so a vertex may contribute twice.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.2, X2, combined neighbourhood label, PDF p. 5 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=5).

import Mathlib.Data.Nat.Basic

namespace R36Paper.Prove2Me

def singletonCount (p q : ℕ) : ℕ :=
  (if p = 1 then 1 else 0) + (if q = 1 then 1 else 0)

end R36Paper.Prove2Me


