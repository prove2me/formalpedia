-- Prove2me | Definitions.hex_8f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:00.554961+00:00
-- url     : https://prove2.me/theorems/8fc83672-97b4-5545-b167-ce68d2ecce65
-- title:
--   Cont Diff On Reframe
-- statement:
--   Definitions and structural lemmas for Cont Diff On Reframe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReframe.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ReframeSmooth
end GlobalTheory.ReframeSmooth


