-- Prove2me | Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqKFiniteOrbitalIntegralGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqKFiniteOrbitalIntegralGapStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:48.286602+00:00
-- url     : https://prove2.me/theorems/da674a32-78d1-5061-832a-1fce7d17acaa
-- title:
--   Amplitude Eq KFinite Orbital Integral Gap Statement
-- statement:
--   Definitions and structural lemmas for Amplitude Eq KFinite Orbital Integral Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqKFiniteOrbitalIntegralGapStatement.lean

import Mathlib
import Definitions.hex_26.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqKFiniteOrbitalIntegralGap
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


