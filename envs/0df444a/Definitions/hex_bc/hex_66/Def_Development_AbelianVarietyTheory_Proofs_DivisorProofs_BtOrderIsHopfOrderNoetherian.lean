-- Prove2me | Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderIsHopfOrderNoetherian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderIsHopfOrderNoetherian
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:29:56.396918+00:00
-- url     : https://prove2.me/theorems/bc66d379-91e5-5dce-900d-b1dd78748337
-- title:
--   Bt Order Is Hopf Order Noetherian
-- statement:
--   Definitions and structural lemmas for Bt Order Is Hopf Order Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BtOrderIsHopfOrderNoetherian.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_46.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHaarMeasureScaling
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacter
import Definitions.hex_87.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormSqOfSimilitudeHermitianSignature
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LKCx.PolyArch
end GlobalTheory.LKCx.PolyArch
namespace GlobalTheory.LKCx
end GlobalTheory.LKCx


