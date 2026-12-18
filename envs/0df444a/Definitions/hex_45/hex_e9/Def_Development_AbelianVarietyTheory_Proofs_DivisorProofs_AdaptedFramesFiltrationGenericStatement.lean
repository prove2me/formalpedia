-- Prove2me | Definitions.hex_45.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramesFiltrationGenericStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramesFiltrationGenericStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:02:04.816594+00:00
-- url     : https://prove2.me/theorems/45e950db-d750-5f91-9809-2838f1b3a1aa
-- title:
--   Adapted Frames Filtration Generic Statement
-- statement:
--   Definitions and structural lemmas for Adapted Frames Filtration Generic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFramesFiltrationGenericStatement.lean

import Mathlib
import Definitions.hex_b3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramesFiltrationGeneric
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


