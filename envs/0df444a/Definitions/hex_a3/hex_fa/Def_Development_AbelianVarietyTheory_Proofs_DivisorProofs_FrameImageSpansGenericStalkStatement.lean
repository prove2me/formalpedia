-- Prove2me | Definitions.hex_a3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameImageSpansGenericStalkStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameImageSpansGenericStalkStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:16.04054+00:00
-- url     : https://prove2.me/theorems/a3fa0497-3ffa-542a-97c6-2b1faefc7b9a
-- title:
--   Frame Image Spans Generic Stalk Statement
-- statement:
--   Definitions and structural lemmas for Frame Image Spans Generic Stalk Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameImageSpansGenericStalkStatement.lean

import Mathlib
import Definitions.hex_a4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameImageSpansGenericStalk
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.VB GlobalTheory.LieFilt GlobalTheory.GrFilt
open GlobalTheory.Twist (resM)
open scoped Classical


