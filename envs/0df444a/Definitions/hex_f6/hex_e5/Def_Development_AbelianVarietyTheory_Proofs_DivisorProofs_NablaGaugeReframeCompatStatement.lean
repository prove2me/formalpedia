-- Prove2me | Definitions.hex_f6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompatStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:55:38.714913+00:00
-- url     : https://prove2.me/theorems/f6e58868-18de-5e77-8d1a-dee0eee0f727
-- title:
--   Nabla Gauge Reframe Compat Statement
-- statement:
--   Definitions and structural lemmas for Nabla Gauge Reframe Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaGaugeReframeCompatStatement.lean

import Mathlib
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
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


