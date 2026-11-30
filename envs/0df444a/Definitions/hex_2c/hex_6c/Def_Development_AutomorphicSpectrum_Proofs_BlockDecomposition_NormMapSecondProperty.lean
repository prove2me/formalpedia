-- Prove2me | Definitions.hex_2c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapSecondProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapSecondProperty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:19.687807+00:00
-- url     : https://prove2.me/theorems/2c6cdfef-ad73-45ca-8e62-d55cd2fbf0ca
-- title:
--   Norm Map Second Property
-- statement:
--   Definitions and structural lemmas for Norm Map Second Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapSecondProperty.lean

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
open Algebra.TensorProduct (includeRight)
namespace GlobalTheory.CompanionTheory.NormLoc
section
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O']
variable {R : Type} [CommRing R] [Algebra O R]
end
end GlobalTheory.CompanionTheory.NormLoc


