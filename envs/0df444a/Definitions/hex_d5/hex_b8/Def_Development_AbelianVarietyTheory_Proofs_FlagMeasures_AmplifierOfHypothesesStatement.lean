-- Prove2me | Definitions.hex_d5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypothesesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypothesesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T04:16:53.573395+00:00
-- url     : https://prove2.me/theorems/d5b811eb-5d59-5a58-9269-d0b3cf869dbf
-- title:
--   Amplifier Of Hypotheses Statement
-- statement:
--   Definitions and structural lemmas for Amplifier Of Hypotheses Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplifierOfHypothesesStatement.lean

import Mathlib
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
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


