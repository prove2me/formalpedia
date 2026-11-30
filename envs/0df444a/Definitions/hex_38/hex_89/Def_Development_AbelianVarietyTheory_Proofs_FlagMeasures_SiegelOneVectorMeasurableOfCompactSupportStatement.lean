-- Prove2me | Definitions.hex_38.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupportStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:27:17.111827+00:00
-- url     : https://prove2.me/theorems/3889abb6-54f9-5b2d-9507-6724257a5ceb
-- title:
--   Siegel One Vector Measurable Of Compact Support Statement
-- statement:
--   Definitions and structural lemmas for Siegel One Vector Measurable Of Compact Support Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelOneVectorMeasurableOfCompactSupportStatement.lean

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupport
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct ENNReal


