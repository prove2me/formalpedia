-- Prove2me | Definitions.hex_09.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:48:01.848565+00:00
-- url     : https://prove2.me/theorems/09703c18-fbb0-4cec-82b0-1aa1afe21214
-- title:
--   Ramification Bound Over Dvr
-- statement:
--   Definitions and structural lemmas for Ramification Bound Over Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
namespace GlobalTheory.PlaceLocalRing
section
variable {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {O : Type} [CommRing O] {β : O →+* K}
end
end GlobalTheory.PlaceLocalRing


