-- Prove2me | Definitions.hex_d0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTrace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:54:07.575024+00:00
-- url     : https://prove2.me/theorems/d02661d6-e374-51e0-9d3c-1ca96566110d
-- title:
--   Chern Two Ddc Ext Trace
-- statement:
--   Definitions and structural lemmas for Chern Two Ddc Ext Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTwoDdcExtTrace.lean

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
namespace GlobalTheory
end GlobalTheory


