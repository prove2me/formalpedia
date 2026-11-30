-- Prove2me | Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalytic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalytic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:51.951869+00:00
-- url     : https://prove2.me/theorems/019163f4-611b-4a7d-be72-4e29cb58e063
-- title:
--   Is Psh Comp Analytic
-- statement:
--   Definitions and structural lemmas for Is Psh Comp Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPshCompAnalytic.lean

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_46.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPshStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PshPullback
open Metric Filter Topology ReciprocityTheory.AnForm.A
open scoped ContDiff
end GlobalTheory.PshPullback


