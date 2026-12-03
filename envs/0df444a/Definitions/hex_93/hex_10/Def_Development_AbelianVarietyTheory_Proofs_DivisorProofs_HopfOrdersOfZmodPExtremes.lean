-- Prove2me | Definitions.hex_93.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrdersOfZmodPExtremes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrdersOfZmodPExtremes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T23:32:18.052951+00:00
-- url     : https://prove2.me/theorems/9310e07a-2fb6-5a23-ba5d-cc3c36568ca8
-- title:
--   Hopf Orders Of Zmod PExtremes
-- statement:
--   Definitions and structural lemmas for Hopf Orders Of Zmod PExtremes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfOrdersOfZmodPExtremes.lean

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIsLocalRingOfUniquePrimeOverStatement
import Definitions.hex_18.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEtStatement
import Definitions.hex_50.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealEtaleOverOriginStatement
import Definitions.hex_00.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrimeStatement
import Definitions.hex_a9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdealUniquePrimeOver
import Definitions.hex_5b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorKernelMemMapIdeal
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
namespace GlobalTheory.OriginPrimes
end GlobalTheory.OriginPrimes


