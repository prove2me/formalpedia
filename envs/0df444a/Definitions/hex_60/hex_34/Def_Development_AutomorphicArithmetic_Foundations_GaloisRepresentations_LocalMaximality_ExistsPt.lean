-- Prove2me | Definitions.hex_60.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsPt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsPt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:56:15.570434+00:00
-- url     : https://prove2.me/theorems/60345523-ab4c-59c9-ad7a-db7714cb119a
-- title:
--   Exists Pt
-- statement:
--   Definitions and structural lemmas for Exists Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ExistsPt.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
namespace UpperTheory.Gal.productCup_of_system
section IntegralMvPolynomialLemmas
variable {L V σ : Type} [Field L] [Algebra ℂ L] (B : Subalgebra ℂ L)
  [AddCommGroup V] [Module L V] [Module ℂ V] [IsScalarTower ℂ L V]
variable [LinearOrder σ]
end IntegralMvPolynomialLemmas
end UpperTheory.Gal.productCup_of_system


