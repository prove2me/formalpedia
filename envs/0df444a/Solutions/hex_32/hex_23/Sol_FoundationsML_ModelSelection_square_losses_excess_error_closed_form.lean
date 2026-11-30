-- Prove2me | solution 1 for FoundationsML.ModelSelection.square_losses_excess_error_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:57.24113+00:00
-- url     : https://prove2.me/submissions/dadd698e-112c-4206-a586-e97a5ba9dd36

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_25.hex_de.Thm_FoundationsML_ModelSelection_square_loss_excess_error_bound
import Theorems.hex_b3.hex_58.Thm_FoundationsML_ModelSelection_squared_hinge_loss_excess_error_bound
import Theorems.hex_26.hex_90.Thm_FoundationsML_ModelSelection_square_and_squared_hinge_phi_loss_pointwise_min

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (h : X → ℝ) (hh_meas : Measurable h) :
    (Integrable (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (h x)) DX →
      ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
        (ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) h -
          ∫ x, 4 * η x * (1 - η x) ∂DX) ^ (1 / 2 : ℝ)) ∧
    (Integrable (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (h x)) DX →
      ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
        (ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) h -
          ∫ x, 4 * η x * (1 - η x) ∂DX) ^ (1 / 2 : ℝ)) := by
  set g : X → ℝ := fun x => 2 * η x - 1 with hg
  have hgm : Measurable g := (hη_meas.const_mul 2).sub_const 1
  have P := fun x => square_and_squared_hinge_phi_loss_pointwise_min (η x) (hη x).1 (hη x).2
  have hsm : Measurable (fun x => 4 * η x * (1 - η x)) :=
    (hη_meas.const_mul 4).mul (measurable_const.sub hη_meas)
  have hbi : Integrable (fun x => 4 * η x * (1 - η x)) DX := by
    refine (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h0 := (hη x).1
    have h1 := (hη x).2
    have hnn : 0 ≤ 4 * η x * (1 - η x) := by
      have : 0 ≤ 1 - η x := by linarith
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    nlinarith [sq_nonneg (2 * η x - 1)]
  constructor
  · intro hh_int
    have hval : ∀ x, PhiLossPointwise η (fun t => (1 + t) ^ 2) x (g x) = 4 * η x * (1 - η x) :=
      fun x => (P x).2.1
    have hmin : ∀ x u, PhiLossPointwise η (fun t => (1 + t) ^ 2) x (g x) ≤
        PhiLossPointwise η (fun t => (1 + t) ^ 2) x u := by
      intro x u; rw [hval]; exact (P x).1 u
    have hgi : Integrable (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (g x)) DX := by
      simp_rw [hval]; exact hbi
    have key := square_loss_excess_error_bound DX η hη_meas hη g hgm hmin hgi h hh_meas hh_int
    have he : ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) g = ∫ x, 4 * η x * (1 - η x) ∂DX := by
      unfold ExpectedPhiLoss
      exact integral_congr_ae (Filter.Eventually.of_forall hval)
    rw [he] at key
    exact key
  · intro hh_int
    have hval : ∀ x, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (g x) =
        4 * η x * (1 - η x) := fun x => (P x).2.2.2
    have hmin : ∀ x u, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (g x) ≤
        PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u := by
      intro x u; rw [hval]; exact (P x).2.2.1 u
    have hgi : Integrable
        (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (g x)) DX := by
      simp_rw [hval]; exact hbi
    have key := squared_hinge_loss_excess_error_bound DX η hη_meas hη g hgm hmin hgi h hh_meas
      hh_int
    have he : ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) g =
        ∫ x, 4 * η x * (1 - η x) ∂DX := by
      unfold ExpectedPhiLoss
      exact integral_congr_ae (Filter.Eventually.of_forall hval)
    rw [he] at key
    exact key
