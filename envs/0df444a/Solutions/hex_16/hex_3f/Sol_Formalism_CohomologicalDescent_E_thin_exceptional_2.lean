-- Prove2me | solution 2 for Formalism.CohomologicalDescent.E.thin_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:11:58.669436+00:00
-- url     : https://prove2.me/submissions/ba19fc76-6827-4efc-b2c6-5d346384e016

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL
import Theorems.hex_fe.hex_22.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_exponent_mul_log_le_choose_mul_log
import Theorems.hex_10.hex_83.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_rank_pos_of_hyp
import Theorems.hex_c8.hex_c3.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_restriction_lambda_antitone
import Theorems.hex_2d.hex_66.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_weight_in_width_range
import Theorems.hex_02.hex_9d.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_width_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
namespace Formalism.CohomologicalDescent.E
theorem _root_.solution : ThinAE := by
  intro hI _ P hH hL ι W hW J τ _ l hl
  have hN := rank_pos_of_hyp P hH
  have h := hI P.Nr (W.lam τ) (restriction_lambda_antitone hW τ) l hl (W.U P τ (P.Nr - 1))
    (W.width P τ).toNat (fun a ha => weight_in_width_range hW τ a ha)
  have hc : (((W.width P τ).toNat : ℕ) : ℝ) = (W.width P τ : ℝ) := by
    have : (((W.width P τ).toNat : ℕ) : ℤ) = W.width P τ := Int.toNat_of_nonneg (width_nonneg hW hN τ)
    exact_mod_cast this
  constructor
  · intro hlt
    apply h.2
    have h1 : (((W.width P τ).toNat : ℕ) : ℝ) < (l : ℝ) := by rw [hc]; exact hlt
    exact_mod_cast h1
  · intro hle
    have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.two_le
    have hle' : (l : ℝ) ≤ (W.width P τ : ℝ) := hle
    exact exponent_mul_log_le_choose_mul_log P.Nr l _ _ _ h.1 hc.le (by linarith)
end Formalism.CohomologicalDescent.E
