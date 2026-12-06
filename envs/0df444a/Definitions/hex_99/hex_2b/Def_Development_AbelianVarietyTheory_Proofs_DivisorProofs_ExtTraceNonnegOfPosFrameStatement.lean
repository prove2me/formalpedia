-- Prove2me | Definitions.hex_99.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrameStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:45.365107+00:00
-- url     : https://prove2.me/theorems/992b1b5e-2933-5bce-a96b-c11238af5bac
-- title:
--   Ext Trace Nonneg Of Pos Frame Statement
-- statement:
--   Definitions and structural lemmas for Ext Trace Nonneg Of Pos Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceNonnegOfPosFrameStatement.lean

import Mathlib
import Definitions.hex_05.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrame
import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms


