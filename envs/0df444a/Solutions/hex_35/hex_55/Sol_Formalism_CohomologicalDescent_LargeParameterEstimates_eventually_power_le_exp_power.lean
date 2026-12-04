-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.eventually_power_le_exp_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:52.734154+00:00
-- url     : https://prove2.me/submissions/908bec6b-e944-4081-87e9-45c66b2daaa9

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution (c a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, c * x ^ a ≤ Real.exp (x ^ δ) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ δ) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hδ
  have h3 := ((tendsto_exp_div_rpow_atTop (a / δ)).comp h1).eventually_ge_atTop (|c| + 1)
  filter_upwards [h3, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hx' : |c| + 1 ≤ Real.exp (x ^ δ) / (x ^ δ) ^ (a / δ) := hx
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hpow : (x ^ δ) ^ (a / δ) = x ^ a := by
    rw [← Real.rpow_mul hx0.le]
    congr 1
    field_simp
  rw [hpow] at hx'
  have hxa : 0 < x ^ a := by positivity
  rw [le_div_iff₀ hxa] at hx'
  have hc : c * x ^ a ≤ (|c| + 1) * x ^ a :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hxa.le
  linarith
end Formalism.CohomologicalDescent.LargeParameterEstimates
