-- Prove2me | Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:36:22.404562+00:00
-- url     : https://prove2.me/theorems/5c7900db-e714-4eac-8085-168dfb23aa29
-- title:
--   Integral Heis Ker Sum Diag
-- statement:
--   Definitions and structural lemmas for Integral Heis Ker Sum Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralHeisKerSumDiag.lean

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_6d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralCharImEqZeroStatement
import Definitions.hex_1f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableExpNegHermStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
namespace GlobalTheory.UnitaryTheta
end GlobalTheory.UnitaryTheta


