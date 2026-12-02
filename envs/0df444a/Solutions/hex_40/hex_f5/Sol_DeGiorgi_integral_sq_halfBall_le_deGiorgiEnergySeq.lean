-- Prove2me | solution 1 for DeGiorgi.integral_sq_halfBall_le_deGiorgiEnergySeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:36:10.455649+00:00
-- url     : https://prove2.me/submissions/35012f48-c69b-4521-9305-3528b648843c

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_cf.hex_04.Thm_DeGiorgi_deGiorgiRadius_gt_half
import Theorems.hex_bd.hex_f7.Thm_DeGiorgi_deGiorgiLevel_lt
import Theorems.hex_c2.hex_49.Thm_DeGiorgi_positivePartSub_antitone
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6c.hex_ca.Thm_DeGiorgi_positivePartSub_nonneg
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume) :
    ∀ n,
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        deGiorgiEnergySeq u x₀ lamStar n := by
  intro n
  have hs : Metric.ball x₀ (1 / 2 : ℝ) ⊆ Metric.ball x₀ (deGiorgiRadius n) := by
    exact Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_gt_half n))
  have hbig_int_half :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume :=
    (hAint n).mono_set hs
  have hpointwise :
      ∀ x ∈ Metric.ball x₀ (1 / 2 : ℝ),
        |positivePartSub u lamStar x| ^ 2 ≤
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 := by
    intro x hx
    have hmono :
        positivePartSub u lamStar x ≤ positivePartSub u (deGiorgiLevel lamStar n) x := by
      exact positivePartSub_antitone (show deGiorgiLevel lamStar n ≤ lamStar by
        linarith [deGiorgiLevel_lt hLamStar n]) x
    have hsmall_nonneg : 0 ≤ positivePartSub u lamStar x := positivePartSub_nonneg
    have hbig_nonneg : 0 ≤ positivePartSub u (deGiorgiLevel lamStar n) x :=
      positivePartSub_nonneg
    have hsq :
        (positivePartSub u lamStar x) ^ 2 ≤
          (positivePartSub u (deGiorgiLevel lamStar n) x) ^ 2 := by
      nlinarith
    simpa [abs_of_nonneg hsmall_nonneg, abs_of_nonneg hbig_nonneg] using hsq
  have hmono_same_set :
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := by
    refine integral_mono_ae hStarInt hbig_int_half ?_
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hx
    exact hpointwise x hx
  have hnonneg :
      ∀ x, 0 ≤ |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 := by
    intro x
    positivity
  have hmono_set :
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (deGiorgiRadius n),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := by
    exact setIntegral_mono_set (hAint n) (ae_of_all _ hnonneg) (ae_of_all _ hs)
  calc
    ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume
        ≤ ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
            |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := hmono_same_set
    _ ≤ ∫ x in Metric.ball x₀ (deGiorgiRadius n),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := hmono_set
    _ = deGiorgiEnergySeq u x₀ lamStar n := by
          simp [deGiorgiEnergySeq]
end DeGiorgi
