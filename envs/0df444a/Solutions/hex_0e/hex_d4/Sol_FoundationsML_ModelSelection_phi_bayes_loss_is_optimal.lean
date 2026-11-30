-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_bayes_loss_is_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:21:14.935387+00:00
-- url     : https://prove2.me/submissions/bb488576-2477-47b6-84eb-fb00a397c1bb

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Theorems.hex_70.hex_5e.Thm_FoundationsML_ModelSelection_phi_bayes_solution_measurable_selection

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (hmono : Monotone Φ)
    (hΦ01 : ∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Φ (-u))
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℝ, ∀ v : ℝ,
      t * Φ (-u) + (1 - t) * Φ u ≤ t * Φ (-v) + (1 - t) * Φ v) :
    ∃ g : X → ℝ, Measurable g ∧
      (∀ x u, PhiLossPointwise η Φ x (g x) ≤ PhiLossPointwise η Φ x u) ∧
      ∀ h : X → ℝ, Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX →
        Integrable (fun x => PhiLossPointwise η Φ x (g x)) DX ∧
          ExpectedPhiLoss DX η Φ g ≤ ExpectedPhiLoss DX η Φ h := by
  obtain ⟨g, hg, hmin⟩ := phi_bayes_solution_measurable_selection η hη_meas hη Φ hΦ hmono hex
  refine ⟨g, hg, hmin, fun h hh => ?_⟩
  have hnn : ∀ v, 0 ≤ Φ v := by
    intro v
    have := hΦ01 (-v)
    rw [neg_neg] at this
    split_ifs at this <;> linarith
  have hLnn : ∀ x u, 0 ≤ PhiLossPointwise η Φ x u := by
    intro x u
    unfold PhiLossPointwise
    have h1 := (hη x).1
    have h2 := (hη x).2
    have := hnn (-u)
    have := hnn u
    positivity
  have hcont : Continuous Φ := by
    have := hΦ.continuousOn_interior
    rw [interior_univ] at this
    exact continuousOn_univ.mp this
  have hgm : Measurable (fun x => PhiLossPointwise η Φ x (g x)) := by
    unfold PhiLossPointwise
    exact (hη_meas.mul (hcont.measurable.comp hg.neg)).add
      ((measurable_const.sub hη_meas).mul (hcont.measurable.comp hg))
  have hgi : Integrable (fun x => PhiLossPointwise η Φ x (g x)) DX := by
    refine hh.mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hLnn x _)]
    exact hmin x (h x)
  refine ⟨hgi, ?_⟩
  unfold ExpectedPhiLoss
  exact integral_mono hgi hh (fun x => hmin x (h x))
