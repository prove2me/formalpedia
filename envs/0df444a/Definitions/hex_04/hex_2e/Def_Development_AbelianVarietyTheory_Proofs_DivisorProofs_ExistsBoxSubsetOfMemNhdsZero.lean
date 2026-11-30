-- Prove2me | Definitions.hex_04.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxSubsetOfMemNhdsZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxSubsetOfMemNhdsZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:59.645187+00:00
-- url     : https://prove2.me/theorems/042e16bd-6f45-5b45-9a53-bdbf043bd4bf
-- title:
--   Exists Box Subset Of Mem Nhds Zero
-- statement:
--   Definitions and structural lemmas for Exists Box Subset Of Mem Nhds Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxSubsetOfMemNhdsZero.lean

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
namespace GlobalTheory.GamMul.NearOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.GamMul.NearOne


