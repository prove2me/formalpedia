-- Prove2me | Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationTensorNormalOfCharZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationTensorNormalOfCharZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T04:40:34.961637+00:00
-- url     : https://prove2.me/theorems/9d9a333d-7e40-594d-9823-3edf877b51ac
-- title:
--   Localization Tensor Normal Of Char Zero
-- statement:
--   Definitions and structural lemmas for Localization Tensor Normal Of Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationTensorNormalOfCharZero.lean

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_a3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainIntegrallyClosedOfCompletionStatement
import Definitions.hex_ab.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramifiedStatement
import Definitions.hex_c1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNoetherianStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationDominatedStatement
import Definitions.hex_26.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorPrimeContractionMaximalStatement
import Definitions.hex_9a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNormalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct


