-- Prove2me | Definitions.hex_57.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiUnipotentModelMeasurableFullMeasureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiUnipotentModelMeasurableFullMeasureStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T04:31:16.840439+00:00
-- url     : https://prove2.me/theorems/5758c789-80d5-5cbe-8699-ac6ba99f7369
-- title:
--   Pi Unipotent Model Measurable Full Measure Statement
-- statement:
--   Definitions and structural lemmas for Pi Unipotent Model Measurable Full Measure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PiUnipotentModelMeasurableFullMeasureStatement.lean

import Mathlib
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiUnipotentModelMeasurableFullMeasure
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors


