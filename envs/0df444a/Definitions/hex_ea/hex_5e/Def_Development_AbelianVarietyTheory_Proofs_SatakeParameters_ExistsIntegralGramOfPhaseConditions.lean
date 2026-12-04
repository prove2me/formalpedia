-- Prove2me | Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralGramOfPhaseConditions
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralGramOfPhaseConditions
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:46.614589+00:00
-- url     : https://prove2.me/theorems/ea5e0cae-7063-59ad-bc41-3975b46b48e1
-- title:
--   Exists Integral Gram Of Phase Conditions
-- statement:
--   Definitions and structural lemmas for Exists Integral Gram Of Phase Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralGramOfPhaseConditions.lean

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_02.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrixStatement
import Definitions.hex_01.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompleteSquareDiagonalNegPowUniformizerStatement
import Definitions.hex_b0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhaseConditionSubIntegralMatrixStatement
import Definitions.hex_e1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhaseConditionIntegralBasisChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.Hk3.HoweDuality.Square
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.HoweDuality.Square


