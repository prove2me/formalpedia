-- Prove2me | Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:00:47.663887+00:00
-- url     : https://prove2.me/theorems/422b8de0-f57f-52c6-b6b9-c5adb1275d8e
-- title:
--   Hermitian Stabiliser Covolume Le Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Stabiliser Covolume Le Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianStabiliserCovolumeLeStatement.lean

import Mathlib
import Definitions.hex_e6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLe
import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical


