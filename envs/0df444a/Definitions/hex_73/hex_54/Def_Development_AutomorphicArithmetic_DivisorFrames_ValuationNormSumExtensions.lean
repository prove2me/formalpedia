-- Prove2me | Definitions.hex_73.hex_54.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationNormSumExtensions
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ValuationNormSumExtensions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:39.920234+00:00
-- url     : https://prove2.me/theorems/73546fae-1b71-50d0-a157-b457618d5a17
-- title:
--   Valuation Norm Sum Extensions
-- statement:
--   Definitions and structural lemmas for Valuation Norm Sum Extensions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationNormSumExtensions.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical
section SlopeTestRemainingChoices
variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K)
  [IsDiscreteValuationRing W] {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra W S]
  [Algebra S L] [IsScalarTower W S L] [IsFractionRing S L] [Module.Finite W S]
end SlopeTestRemainingChoices


