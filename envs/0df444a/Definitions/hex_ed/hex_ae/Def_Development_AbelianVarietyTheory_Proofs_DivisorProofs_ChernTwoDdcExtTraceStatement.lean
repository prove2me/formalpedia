-- Prove2me | Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTraceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTraceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:16.881849+00:00
-- url     : https://prove2.me/theorems/edae65e6-8025-5a46-a22a-6f90834c34ab
-- title:
--   Chern Two Ddc Ext Trace Statement
-- statement:
--   Definitions and structural lemmas for Chern Two Ddc Ext Trace Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTwoDdcExtTraceStatement.lean

import Mathlib
import Definitions.hex_d0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTrace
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


