-- Prove2me | Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:09.665268+00:00
-- url     : https://prove2.me/theorems/0ac67fba-8f4a-4107-a75d-b7f739c87a09
-- title:
--   Norm Map First Property
-- statement:
--   Definitions and structural lemmas for Norm Map First Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
namespace GlobalTheory.CompanionTheory.NormOnto
end GlobalTheory.CompanionTheory.NormOnto
namespace GlobalTheory.CompanionTheory.NormOnto
section Core
variable {B : Type*} [CommRing B]
def pull (T : RingAut B) (I : Ideal B) : Ideal B := I.comap (T : B →+* B)
end Core
end GlobalTheory.CompanionTheory.NormOnto
namespace GlobalTheory.CompanionTheory.NormOnto
section Core2
variable {B : Type*} [CommRing B]
end Core2
end GlobalTheory.CompanionTheory.NormOnto
namespace GlobalTheory.CompanionTheory.NormOnto
end GlobalTheory.CompanionTheory.NormOnto


