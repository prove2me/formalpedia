-- Prove2me | Definitions.hex_1f.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AffSmulOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AffSmulOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:25:39.519813+00:00
-- url     : https://prove2.me/theorems/1ffa2bd1-4f2e-56f7-b991-1811a3d1a85b
-- title:
--   Aff Smul One
-- statement:
--   Definitions and structural lemmas for Aff Smul One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/AffSmulOne.lean

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
section
variable {R : Type} [CommRing R]
noncomputable def aff (x y : M4 R) : M4 R[X] := Matrix.of fun i j => (1 - X) * C (x i j) + X * C (y i j)
structure Cong (x y : M4 R) : Prop where
  x01 : x 0 1 = 0
  x03 : x 0 3 = 0
  x21 : x 2 1 = 0
  x23 : x 2 3 = 0
  y01 : y 0 1 = 0
  y03 : y 0 3 = 0
  y21 : y 2 1 = 0
  y23 : y 2 3 = 0
  e00 : x 0 0 = y 0 0
  e02 : x 0 2 = y 0 2
  e20 : x 2 0 = y 2 0
  e22 : x 2 2 = y 2 2
  e11 : x 1 1 = y 1 1
  e13 : x 1 3 = y 1 3
  e31 : x 3 1 = y 3 1
  e33 : x 3 3 = y 3 3
end
end UpperTheory.V.Ws


