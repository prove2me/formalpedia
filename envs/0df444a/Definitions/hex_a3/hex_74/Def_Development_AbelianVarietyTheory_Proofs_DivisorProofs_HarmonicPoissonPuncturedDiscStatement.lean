-- Prove2me | Definitions.hex_a3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:32:25.869801+00:00
-- url     : https://prove2.me/theorems/a3742468-209a-551f-baf5-09f626ebfac3
-- title:
--   Harmonic Poisson Punctured Disc Statement
-- statement:
--   Definitions and structural lemmas for Harmonic Poisson Punctured Disc Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPoissonPuncturedDiscStatement.lean

import Mathlib
import Definitions.hex_79.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDisc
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


