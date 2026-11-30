-- Prove2me | Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominance
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominance
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:35:07.96162+00:00
-- url     : https://prove2.me/theorems/ad257239-5d19-5362-a1a5-d0bc96898e73
-- title:
--   Valuation Ring Prime Dominance
-- statement:
--   Definitions and structural lemmas for Valuation Ring Prime Dominance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingPrimeDominance.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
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
namespace GlobalTheory.GenericCentre
end GlobalTheory.GenericCentre


