-- Prove2me | Definitions.hex_5c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtensionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:38:25.230543+00:00
-- url     : https://prove2.me/theorems/5cc46985-5366-4b86-a9de-c939712c68b1
-- title:
--   Levi Form Zero Extension Statement
-- statement:
--   Definitions and structural lemmas for Levi Form Zero Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormZeroExtensionStatement.lean

import Mathlib
import Definitions.hex_89.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtension
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff


