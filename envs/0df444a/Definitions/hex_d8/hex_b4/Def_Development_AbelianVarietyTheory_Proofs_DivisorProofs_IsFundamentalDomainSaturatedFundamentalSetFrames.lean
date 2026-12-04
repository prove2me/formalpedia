-- Prove2me | Definitions.hex_d8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainSaturatedFundamentalSetFrames
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainSaturatedFundamentalSetFrames
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:25:31.692295+00:00
-- url     : https://prove2.me/theorems/d8b4a8f6-e8f9-5352-8189-2226482b0e1a
-- title:
--   Is Fundamental Domain Saturated Fundamental Set Frames
-- statement:
--   Definitions and structural lemmas for Is Fundamental Domain Saturated Fundamental Set Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainSaturatedFundamentalSetFrames.lean

import Mathlib
import Definitions.hex_5b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarChart
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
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
namespace GlobalTheory.FundFrames
open scoped Pointwise
end GlobalTheory.FundFrames


