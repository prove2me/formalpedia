-- Prove2me | Definitions.hex_8d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMassOneCutoffDoubleCosetIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMassOneCutoffDoubleCosetIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T19:10:33.306154+00:00
-- url     : https://prove2.me/theorems/8d65fb65-9f99-50c6-b0ef-65b38a39c085
-- title:
--   Exists Mass One Cutoff Double Coset Integral Statement
-- statement:
--   Definitions and structural lemmas for Exists Mass One Cutoff Double Coset Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMassOneCutoffDoubleCosetIntegralStatement.lean

import Mathlib
import Definitions.hex_8d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMassOneCutoffDoubleCosetIntegral
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct


