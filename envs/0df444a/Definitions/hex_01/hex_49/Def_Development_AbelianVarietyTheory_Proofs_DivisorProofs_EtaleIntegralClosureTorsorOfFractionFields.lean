-- Prove2me | Definitions.hex_01.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTorsorOfFractionFields
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTorsorOfFractionFields
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:14.051486+00:00
-- url     : https://prove2.me/theorems/0149e73a-100d-5916-812b-cf39d847d25d
-- title:
--   Etale Integral Closure Torsor Of Fraction Fields
-- statement:
--   Definitions and structural lemmas for Etale Integral Closure Torsor Of Fraction Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureTorsorOfFractionFields.lean

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginTransport


