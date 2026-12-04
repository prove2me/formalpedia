-- Prove2me | Definitions.hex_cb.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovolStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovolStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:37:51.868235+00:00
-- url     : https://prove2.me/theorems/cb13930c-2586-5b8b-abf7-1da8cc8c85f6
-- title:
--   Lintegral Tsum Cosets Fundamental Domain Eq Covol Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Tsum Cosets Fundamental Domain Eq Covol Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralTsumCosetsFundamentalDomainEqCovolStatement.lean

import Mathlib
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovol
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


