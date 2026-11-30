-- Prove2me | solution 1 for ThreeSum.WeightedGlobalCountFrontendBudget.principal_exponent_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:20:14.725678+00:00
-- url     : https://prove2.me/submissions/1f6ff0f4-1c1d-45d2-ac16-ddf7ac37c98a

import Definitions.hex_30.hex_21.Def_Submission_Weighted_PreparedBudget
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f6.hex_2a.Def_Submission_Weighted_CountFrontend
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_b4.hex_3f.Def_Submission_Weighted_Global_CountFrontendBudget

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCountFrontendBudget
open Filter Real Asymptotics
open TernaryJointType WeightedGlobalBank WeightedGlobalParameters WeightedGlobalDimensionBounds
open WeightedGlobalEntropyRates WeightedGlobalLocalParameters WeightedGlobalCoverScale WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalCoverCapParameters
open WeightedGlobalOversizeOverhead WeightedGlobalOversizeDimensions WeightedGlobalPrincipalDimensions
open LightWeightedNearPair
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace ThreeSum.WeightedGlobalCountFrontendBudget
theorem _root_.solution {K m : ℕ} (hK : 100000000000000000000≤K) (c d : ℕ)
    (hgood : GoodBlock K m)
    (hover : overheadCharge (selectedMoment K) c d m<microAllowance K) :
    principalExponent K (selectedMoment K) c d m<frontendExponent := by
  have hmax : max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)<softCertificate :=
    max_lt hgood.2.1 hgood.2.2.1
  have hkr : (100000000000000000000 : ℝ)≤K := by exact_mod_cast hK
  have hkp : (0 : ℝ)<K := by linarith
  have hmicro : microAllowance K<(1/1250000000 : ℝ) := by
    unfold microAllowance
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hsum := add_lt_add hmax hover
  have hbound : softCertificate+microAllowance K<frontendExponent := by
    norm_num [softCertificate,frontendExponent]
    linarith
  exact hsum.trans hbound
end ThreeSum.WeightedGlobalCountFrontendBudget
