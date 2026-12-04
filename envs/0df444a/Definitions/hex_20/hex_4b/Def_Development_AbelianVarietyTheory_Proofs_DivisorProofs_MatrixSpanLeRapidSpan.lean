-- Prove2me | Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSpanLeRapidSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSpanLeRapidSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:58.114351+00:00
-- url     : https://prove2.me/theorems/204bf35e-01ab-5c7e-a14f-7e98f3750bb2
-- title:
--   Matrix Span Le Rapid Span
-- statement:
--   Definitions and structural lemmas for Matrix Span Le Rapid Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixSpanLeRapidSpan.lean

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_6b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumnStatement
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothKernelRepresentationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory NumberField
namespace GlobalTheory.JSW
open GlobalTheory.CuspRep
end GlobalTheory.JSW


