-- Prove2me | Definitions.hex_e7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalChartInertPlaceUnitaryPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalChartInertPlaceUnitaryPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:37:02.047385+00:00
-- url     : https://prove2.me/theorems/e74b3d8b-cf82-51ab-a139-15ad3fdd2750
-- title:
--   Exists Local Chart Inert Place Unitary Pair
-- statement:
--   Definitions and structural lemmas for Exists Local Chart Inert Place Unitary Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalChartInertPlaceUnitaryPair.lean

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceLocalFieldDataStatement
import Definitions.hex_fc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceOrthonormalSelfDualFrameStatement
import Definitions.hex_27.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceSeesawWScalarFrameStatement
import Definitions.hex_31.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHermitianFormInertPointEqLocalFormStatement
import Definitions.hex_79.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlacePointSupportedAndSurjectiveStatement
import Definitions.hex_09.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPointMemTensorLatticeIffIntegralCoordsStatement
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceActionOnTensorCoordsStatement
import Definitions.hex_e1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceUnitaryAdelicHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertBridge
open GlobalTheory.InertCoord
end GlobalTheory.InertBridge
end


