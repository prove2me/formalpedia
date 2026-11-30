-- Prove2me | Definitions.hex_a6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegrals
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegrals
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T02:27:02.769683+00:00
-- url     : https://prove2.me/theorems/a6e762d5-4769-58df-92ae-605064523454
-- title:
--   Quotient Integral Eq Zero Of Normalised Coset Integrals
-- statement:
--   Definitions and structural lemmas for Quotient Integral Eq Zero Of Normalised Coset Integrals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralEqZeroOfNormalisedCosetIntegrals.lean

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
noncomputable section
namespace GlobalTheory.Orb
section Weight
variable {H : Type} [Group H]
variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
end Weight
end GlobalTheory.Orb


