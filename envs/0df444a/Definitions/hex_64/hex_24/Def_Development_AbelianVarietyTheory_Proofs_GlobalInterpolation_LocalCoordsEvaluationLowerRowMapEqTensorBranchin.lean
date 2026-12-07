-- Prove2me | Definitions.hex_64.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCoordsEvaluationLowerRowMapEqTensorBranchin
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCoordsEvaluationLowerRowMapEqTensorBranchin
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:38:59.790128+00:00
-- url     : https://prove2.me/theorems/64248136-1a5a-5395-a2fa-59a1759011c9
-- title:
--   Local Coords Evaluation Lower Row Map Eq Tensor Branchin
-- statement:
--   Definitions and structural lemmas for Local Coords Evaluation Lower Row Map Eq Tensor Branchin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalCoordsEvaluationLowerRowMapEqTensorBranchin.lean

import Mathlib
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
import Definitions.hex_90.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueWeightsEqDescentShiftedWeightsInterlaceStatement
import Definitions.hex_cb.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeightsranchOne
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RhoVrBrAtEqBrStd
import Definitions.hex_39.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevelPrimePointModelRealisation
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PerQ.Co
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
end GlobalTheory.PerQ.Co
end


