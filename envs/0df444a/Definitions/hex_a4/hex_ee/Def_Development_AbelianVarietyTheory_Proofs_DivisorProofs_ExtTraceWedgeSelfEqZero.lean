-- Prove2me | Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:54:26.757238+00:00
-- url     : https://prove2.me/theorems/a4eeec72-d3c8-5c2f-828e-41c5e6b6f8cd
-- title:
--   Ext Trace Wedge Self Eq Zero
-- statement:
--   Definitions and structural lemmas for Ext Trace Wedge Self Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceWedgeSelfEqZero.lean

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
namespace GlobalTheory.SqZeroLine
end GlobalTheory.SqZeroLine


