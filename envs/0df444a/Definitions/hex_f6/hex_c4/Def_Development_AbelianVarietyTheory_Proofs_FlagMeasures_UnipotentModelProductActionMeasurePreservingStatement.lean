-- Prove2me | Definitions.hex_f6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelProductActionMeasurePreservingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelProductActionMeasurePreservingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T04:31:05.458578+00:00
-- url     : https://prove2.me/theorems/f6c4ab58-a37a-5323-bedc-0f4be132a896
-- title:
--   Unipotent Model Product Action Measure Preserving Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Model Product Action Measure Preserving Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentModelProductActionMeasurePreservingStatement.lean

import Mathlib
import Definitions.hex_29.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelProductActionMeasurePreserving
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


