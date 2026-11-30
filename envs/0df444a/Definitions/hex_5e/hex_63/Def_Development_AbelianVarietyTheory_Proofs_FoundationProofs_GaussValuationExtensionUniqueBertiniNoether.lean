-- Prove2me | Definitions.hex_5e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoether
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoether
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:21.79154+00:00
-- url     : https://prove2.me/theorems/5e632d44-1c9d-5285-b15d-19a5e38f237e
-- title:
--   Gauss Valuation Extension Unique Bertini Noether
-- statement:
--   Definitions and structural lemmas for Gauss Valuation Extension Unique Bertini Noether, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussValuationExtensionUniqueBertiniNoether.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMonicIrreducibleIntegralPrimitiveElementStatement
import Definitions.hex_62.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisationStatement
import Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOverStatement
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringLeOfResidueIndependentStatement
import Definitions.hex_96.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionCoeffMemNonunitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
namespace GlobalTheory.BertiniNoether
end GlobalTheory.BertiniNoether


