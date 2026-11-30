-- Prove2me | Definitions.hex_99.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeHsNormLeDegreeBoundRealPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeHsNormLeDegreeBoundRealPlaceStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:09.108148+00:00
-- url     : https://prove2.me/theorems/99d048a5-6b1c-56e2-808d-36c177281d89
-- title:
--   Amplitude Hs Norm Le Degree Bound Real Place Statement
-- statement:
--   Definitions and structural lemmas for Amplitude Hs Norm Le Degree Bound Real Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeHsNormLeDegreeBoundRealPlaceStatement.lean

import Mathlib
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeHsNormLeDegreeBoundRealPlace
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal


