-- Prove2me | Definitions.hex_83.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSpanSubmoduleSectionSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSpanSubmoduleSectionSumStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T21:43:25.213666+00:00
-- url     : https://prove2.me/theorems/83091a6a-4879-5020-b848-da0d9443e934
-- title:
--   Generic Span Submodule Section Sum Statement
-- statement:
--   Definitions and structural lemmas for Generic Span Submodule Section Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericSpanSubmoduleSectionSumStatement.lean

import Mathlib
import Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSpanSubmoduleSectionSum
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


