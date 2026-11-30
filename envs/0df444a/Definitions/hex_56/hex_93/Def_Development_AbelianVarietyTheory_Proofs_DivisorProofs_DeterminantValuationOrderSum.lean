-- Prove2me | Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:27:20.551212+00:00
-- url     : https://prove2.me/theorems/56936c5a-0beb-577b-8a42-1d08d5c561ce
-- title:
--   Determinant Valuation Order Sum
-- statement:
--   Definitions and structural lemmas for Determinant Valuation Order Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantValuationOrderSum.lean

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionSurjectiveEigenStatement
import Definitions.hex_4a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetLineCoordinateIsoStatement
import Definitions.hex_35.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeScalingValuationEqStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


