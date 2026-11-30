-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_eq_3297ec8579da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:16:15.190391+00:00
-- url     : https://prove2.me/submissions/9b23b55b-18f4-4b2b-9f56-fe66dd6713bf

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
import Theorems.hex_7a.hex_96.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_esum_pos_3b3b4f782b6d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (X : EmbDatum D) (φA : TwistWeight X.A X.L₂ X.L D) (T : ℕ) (t : ℝ)
    (j : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source) (a S : ℝ) :
    a * S ^ (-(t + 1)) * Real.exp (-(φA.φ j x + ((T : ℝ) - 1 - t) * fsWeight X.e j x)) =
      a * Real.exp (-(φA.φ j x + (T : ℝ) * fsWeight X.e j x)) *
        (S ^ (-(t + 1)) * (∑ k, ‖X.e k j x‖ ^ 2) ^ (t + 1)) := by
  have hE := esum_pos X j x hx
  rw [Real.rpow_def_of_pos hE (t + 1)]
  unfold fsWeight
  have : Real.exp (-(φA.φ j x + ((T : ℝ) - 1 - t) * Real.log (∑ k, ‖X.e k j x‖ ^ 2))) =
      Real.exp (-(φA.φ j x + (T : ℝ) * Real.log (∑ k, ‖X.e k j x‖ ^ 2))) *
        Real.exp (Real.log (∑ k, ‖X.e k j x‖ ^ 2) * (t + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
