-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.eventually_large_parameter_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:29.906183+00:00
-- url     : https://prove2.me/submissions/36686add-d52c-4cd5-9084-55995777e51f

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_35.hex_55.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_eventually_power_le_exp_power
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
private theorem rpow_add_mul_eq_pow_mul_pow (x C e : ℝ) (hx : 0 < x) (p q r : ℕ) :
    x ^ (C * (p : ℝ) + (q : ℝ) + e * (r : ℝ)) = (x ^ C) ^ p * x ^ q * (x ^ e) ^ r := by
  rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_mul hx.le, Real.rpow_mul hx.le,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
private theorem eventually_mul_pow_le_exp_rpow (c C e δ : ℝ) (hδ : 0 < δ) (p q r : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, c * ((x ^ C) ^ p * x ^ q * (x ^ e) ^ r) ≤ Real.exp (x ^ δ) := by
  filter_upwards [eventually_power_le_exp_power c (C * (p : ℝ) + (q : ℝ) + e * (r : ℝ)) δ hδ,
    Filter.eventually_gt_atTop (0 : ℝ)] with x h hx
  rwa [rpow_add_mul_eq_pow_mul_pow x C e hx p q r] at h
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution : BigEv := by
  intro ε C hε
  have hε3 : 0 < ε / 3 := by positivity
  have e1 := Filter.eventually_ge_atTop (5 : ℝ)
  have e2 := (tendsto_rpow_atTop hε).eventually_ge_atTop (4 : ℝ)
  have e3 := eventually_power_le_exp_power 12 ε (ε / 3) hε3
  have e4 := eventually_mul_pow_le_exp_rpow 5.2 C 0 (ε / 3) hε3 3 1 0
  have e5 := eventually_mul_pow_le_exp_rpow 40 C ε (ε / 3) hε3 7 2 1
  have e6 := eventually_mul_pow_le_exp_rpow 40 C ε ε hε 7 2 3
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx0 x hx
  have h2' : (4 : ℝ) ≤ x ^ ε := h2
  refine ⟨h1, h2', ?_, ?_, ?_, ?_⟩
  · linarith
  · have e : (5.2 : ℝ) * (x ^ C) ^ 3 * x = 5.2 * ((x ^ C) ^ 3 * x ^ 1 * (x ^ (0 : ℝ)) ^ 0) := by
      ring
    linarith
  · have e : (40 : ℝ) * (x ^ C) ^ 7 * x ^ 2 * x ^ ε = 40 * ((x ^ C) ^ 7 * x ^ 2 * (x ^ ε) ^ 1) := by
      ring
    linarith
  · have e : (40 : ℝ) * (x ^ C) ^ 7 * x ^ 2 * (x ^ ε) ^ 3
        = 40 * ((x ^ C) ^ 7 * x ^ 2 * (x ^ ε) ^ 3) := by ring
    linarith
end Formalism.CohomologicalDescent.LargeParameterEstimates
