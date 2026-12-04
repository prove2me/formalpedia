-- Prove2me | Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolicStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:21.639593+00:00
-- url     : https://prove2.me/theorems/b754ac32-6d08-5bd7-8832-3dcd19add2a2
-- title:
--   Unfold Mirabolic Statement
-- statement:
--   Definitions and structural lemmas for Unfold Mirabolic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldMirabolicStatement.lean

import Mathlib
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.MirTower
open scoped ENNReal NNReal ComplexConjugate


