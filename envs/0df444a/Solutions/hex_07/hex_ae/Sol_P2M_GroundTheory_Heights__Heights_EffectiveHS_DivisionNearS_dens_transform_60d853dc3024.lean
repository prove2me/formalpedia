-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_transform_60d853dc3024
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:44.473864+00:00
-- url     : https://prove2.me/submissions/b36617d3-73f0-46db-8216-5691ae78e29d

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
import Theorems.hex_8a.hex_de.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exp_identity_b420883b93ec
import Theorems.hex_7a.hex_96.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_esum_pos_3b3b4f782b6d
import Theorems.hex_c2.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_esum_transform_b6b47beb9702
import Theorems.hex_2f.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_transform_ea7455d67ccd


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
theorem _root_.solution (X : EmbDatum D) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L D)
    (T : ℕ) (t : ℝ) (F : Fin X.A.n → X.U → ℂ) (hF : F ∈ topSections X.A X.L₂ X.L (D + T))
    (j c : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart c).source) :
    2 ^ D * ‖F j x‖ ^ 2 * (∑ i, ‖Z.s i j x‖ ^ 2) ^ (-(t + 1)) *
        Real.exp (-(φA.φ j x + ((T : ℝ) - 1 - t) * fsWeight X.e j x)) =
      ‖jac X.A j c x‖ ^ 2 * (2 ^ D * ‖F c x‖ ^ 2 * (∑ i, ‖Z.s i c x‖ ^ 2) ^ (-(t + 1)) *
        Real.exp (-(φA.φ c x + ((T : ℝ) - 1 - t) * fsWeight X.e c x))) := by
  have hG : 0 < ‖X.L.g j c x‖ ^ 2 := by
    have := X.L.ne_zero j c x hx; positivity
  have hg₂ : 0 < ‖X.L₂.g j c x‖ ^ 2 := by
    have := X.L₂.ne_zero j c x hx; positivity
  have hE := esum_pos X c x hx.2
  have hS : 0 ≤ ∑ i, ‖Z.s i c x‖ ^ 2 := by positivity
  have hFj : ‖F j x‖ ^ 2 = ‖jac X.A j c x‖ ^ 2 * ‖X.L₂.g j c x‖ ^ 2 *
      (‖X.L.g j c x‖ ^ 2) ^ (D + T) * ‖F c x‖ ^ 2 := by
    rw [hF.2.1 j c x hx, norm_mul, norm_mul, norm_mul, norm_pow]; ring
  have key := exp_identity (D := D) T t _ _ (∑ k, ‖X.e k c x‖ ^ 2) (φA.φ c x) hG hg₂
  rw [hFj, ssum_transform X Z j c x hx, Real.mul_rpow hG.le hS, φA.compat j c x hx]
  unfold fsWeight
  rw [esum_transform X j c x hx, Real.log_mul hG.ne' hE.ne', ← key]
  ring
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
