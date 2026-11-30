-- Prove2me | Definitions.hex_7a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMap
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:51:14.279435+00:00
-- url     : https://prove2.me/theorems/7af97209-066c-5373-acf6-5d9427ff8f90
-- title:
--   Det Matrix Sandwich Linear Map
-- statement:
--   Definitions and structural lemmas for Det Matrix Sandwich Linear Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetMatrixSandwichLinearMap.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_c9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetRealSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
namespace GlobalTheory.MatMulDet
end GlobalTheory.MatMulDet


