-- Prove2me | Definitions.hex_48.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVector
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:47.709565+00:00
-- url     : https://prove2.me/theorems/4813c047-20cd-5fba-9e7c-d4ca2b108637
-- title:
--   One Vector
-- statement:
--   Definitions and structural lemmas for One Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVector.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPullStatement
import Definitions.hex_40.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelTraceIntegrableStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEqStatement
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseCommStatement
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearCombStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.OneVec
open GlobalTheory.TorsionForm
end GlobalTheory.TorsionForm.OneVec


