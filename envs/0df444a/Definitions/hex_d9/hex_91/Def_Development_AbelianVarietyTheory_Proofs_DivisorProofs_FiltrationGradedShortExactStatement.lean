-- Prove2me | Definitions.hex_d9.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedShortExactStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedShortExactStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:47:58.566886+00:00
-- url     : https://prove2.me/theorems/d99159f7-13f2-5c55-8412-52662ae971ca
-- title:
--   Filtration Graded Short Exact Statement
-- statement:
--   Definitions and structural lemmas for Filtration Graded Short Exact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationGradedShortExactStatement.lean

import Mathlib
import Definitions.hex_8d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedShortExact
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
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


