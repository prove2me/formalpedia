-- Prove2me | Definitions.hex_0e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrder
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrder
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:34:00.988572+00:00
-- url     : https://prove2.me/theorems/0e31f5c9-b1b9-415d-b45c-3f589d9adf74
-- title:
--   Determinant Valuation Order
-- statement:
--   Definitions and structural lemmas for Determinant Valuation Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantValuationOrder.lean

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionSurjectiveEigenStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


