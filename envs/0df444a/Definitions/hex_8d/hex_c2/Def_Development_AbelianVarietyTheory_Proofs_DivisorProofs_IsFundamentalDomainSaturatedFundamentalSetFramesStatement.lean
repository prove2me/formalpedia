-- Prove2me | Definitions.hex_8d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainSaturatedFundamentalSetFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainSaturatedFundamentalSetFramesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:24.486333+00:00
-- url     : https://prove2.me/theorems/8dc29dcf-1110-5656-be3e-6d19150b782c
-- title:
--   Is Fundamental Domain Saturated Fundamental Set Frames Statement
-- statement:
--   Definitions and structural lemmas for Is Fundamental Domain Saturated Fundamental Set Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainSaturatedFundamentalSetFramesStatement.lean

import Mathlib
import Definitions.hex_d8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainSaturatedFundamentalSetFrames
import Mathlib
import Definitions.hex_5b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarChart
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume GlobalTheory.FlagQuotHaar
open scoped ENNReal


