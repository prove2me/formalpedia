-- Prove2me | Definitions.hex_29.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelProductActionMeasurePreserving
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelProductActionMeasurePreserving
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:56.343536+00:00
-- url     : https://prove2.me/theorems/2918f127-91cd-5494-80da-f452c5c812e6
-- title:
--   Unipotent Model Product Action Measure Preserving
-- statement:
--   Definitions and structural lemmas for Unipotent Model Product Action Measure Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentModelProductActionMeasurePreserving.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinatesStatement
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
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
namespace GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN


