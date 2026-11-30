-- Prove2me | solution 1 for GlobalTheory.ArcFlow.map_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:30:05.931124+00:00
-- url     : https://prove2.me/submissions/c7ccd682-b35c-4c9a-af8f-f3effba2ae20

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ArcFlow
theorem _root_.solution (τ : E →+* ℂ) (z : E) : τ (cc z) = starRingEnd ℂ (τ z) :=
  IsCMField.complexEmbedding_complexConj E τ z
end GlobalTheory.ArcFlow
