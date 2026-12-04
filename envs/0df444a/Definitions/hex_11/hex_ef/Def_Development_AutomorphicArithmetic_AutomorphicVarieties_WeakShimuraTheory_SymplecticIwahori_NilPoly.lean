-- Prove2me | Definitions.hex_11.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_NilPoly
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_NilPoly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:03.466692+00:00
-- url     : https://prove2.me/theorems/11ef6da7-063d-534d-8077-c02305d09254
-- title:
--   Nil Poly
-- statement:
--   Definitions and structural lemmas for Nil Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/NilPoly.lean

import Definitions.hex_bf.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_AdjMulSelf
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Ideal.GoingUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Pp


