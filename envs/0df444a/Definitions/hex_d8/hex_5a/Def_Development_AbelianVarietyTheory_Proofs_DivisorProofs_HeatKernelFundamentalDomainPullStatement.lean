-- Prove2me | Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPullStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPullStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:42:06.309039+00:00
-- url     : https://prove2.me/theorems/d85a747e-a63a-5c1f-896b-8afb33cb76cf
-- title:
--   Heat Kernel Fundamental Domain Pull Statement
-- statement:
--   Definitions and structural lemmas for Heat Kernel Fundamental Domain Pull Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPullStatement.lean

import Mathlib
import Definitions.hex_1a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff


