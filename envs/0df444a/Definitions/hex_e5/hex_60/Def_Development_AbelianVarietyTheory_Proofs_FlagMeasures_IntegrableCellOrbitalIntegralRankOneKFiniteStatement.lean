-- Prove2me | Definitions.hex_e5.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableCellOrbitalIntegralRankOneKFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableCellOrbitalIntegralRankOneKFiniteStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:23.726408+00:00
-- url     : https://prove2.me/theorems/e560056e-cab0-58b3-8f5c-103b3691ff82
-- title:
--   Integrable Cell Orbital Integral Rank One KFinite Statement
-- statement:
--   Definitions and structural lemmas for Integrable Cell Orbital Integral Rank One KFinite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableCellOrbitalIntegralRankOneKFiniteStatement.lean

import Mathlib
import Definitions.hex_ee.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableCellOrbitalIntegralRankOneKFinite
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


