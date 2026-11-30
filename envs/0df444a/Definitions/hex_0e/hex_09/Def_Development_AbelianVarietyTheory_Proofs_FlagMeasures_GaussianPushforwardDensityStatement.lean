-- Prove2me | Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:34:36.918236+00:00
-- url     : https://prove2.me/theorems/0e09f1cd-7a8a-505e-b4bb-b67b5ddf81c9
-- title:
--   Gaussian Pushforward Density Statement
-- statement:
--   Definitions and structural lemmas for Gaussian Pushforward Density Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianPushforwardDensityStatement.lean

import Mathlib
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensity
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct


