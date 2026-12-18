-- Prove2me | Definitions.hex_dd.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulExactWeaklyRegular
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulExactWeaklyRegular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:21:11.398551+00:00
-- url     : https://prove2.me/theorems/dddea3fb-00a9-525e-b1bc-2812e46c9a19
-- title:
--   Koszul Exact Weakly Regular
-- statement:
--   Definitions and structural lemmas for Koszul Exact Weakly Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulExactWeaklyRegular.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_56.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PlacewiseToOutsideS
import Definitions.hex_25.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RelativeK1Module
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct Pointwise
section
variable {σ E : Type} [LinearOrder σ] [AddCommGroup E] [Module ℂ E]
end
section
variable {R κ : Type} [CommRing R] [Algebra ℂ R] [LinearOrder κ]
  {N N' : Type} [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
  [AddCommGroup N'] [Module R N'] [Module ℂ N'] [IsScalarTower ℂ R N']
end
section
variable {R κ : Type} [CommRing R] [Algebra ℂ R] [LinearOrder κ] [Fintype κ]
end


