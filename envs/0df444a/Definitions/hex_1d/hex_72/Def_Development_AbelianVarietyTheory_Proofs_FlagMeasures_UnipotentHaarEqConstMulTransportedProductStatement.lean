-- Prove2me | Definitions.hex_1d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstMulTransportedProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstMulTransportedProductStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:56.375414+00:00
-- url     : https://prove2.me/theorems/1d721477-6c6d-5957-a905-92fcb4da50f1
-- title:
--   Unipotent Haar Eq Const Mul Transported Product Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Haar Eq Const Mul Transported Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentHaarEqConstMulTransportedProductStatement.lean

import Mathlib
import Definitions.hex_d8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstMulTransportedProduct
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


