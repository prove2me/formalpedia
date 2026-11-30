-- Prove2me | Definitions.hex_79.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_AdjugateCornerEqMinor
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_AdjugateCornerEqMinor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:18.50808+00:00
-- url     : https://prove2.me/theorems/79bced5b-649d-5412-b4c6-18f34f4cc675
-- title:
--   Adjugate Corner Eq Minor
-- statement:
--   Definitions and structural lemmas for Adjugate Corner Eq Minor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/AdjugateCornerEqMinor.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
def m2 {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) : R :=
  A i i * A j j - A i j * A j i
def m3 {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) (i j k : Fin 4) : R :=
  A i i * A j j * A k k - A i i * A j k * A k j - A i j * A j i * A k k + A i j * A j k * A k i
    + A i k * A j i * A k j - A i k * A j j * A k i
def dsc {R : Type} [CommRing R] (b c d e : R) : R :=
  256 * e ^ 3 - 192 * b * d * e ^ 2 - 128 * c ^ 2 * e ^ 2 + 144 * c * d ^ 2 * e - 27 * d ^ 4
   + 144 * b ^ 2 * c * e ^ 2 - 6 * b ^ 2 * d ^ 2 * e - 80 * b * c ^ 2 * d * e + 18 * b * c * d ^ 3
   + 16 * c ^ 4 * e - 4 * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 + 18 * b ^ 3 * c * d * e
   - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2
def tm {R : Type} [CommRing R] (b c d e : R) (k : ℤ) (i j l m : ℕ) : R :=
  (k : R) * b ^ i * c ^ j * d ^ l * e ^ m


