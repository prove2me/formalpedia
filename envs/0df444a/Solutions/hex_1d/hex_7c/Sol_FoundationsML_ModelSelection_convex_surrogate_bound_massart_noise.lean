-- Prove2me | solution 1 for FoundationsML.ModelSelection.convex_surrogate_bound_massart_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:10.120906+00:00
-- url     : https://prove2.me/submissions/5a35c773-4964-47e4-9bff-27c66b163260

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_04.hex_ff.Thm_FoundationsML_ModelSelection_phi_zero_le_phi_loss_of_disagreement
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (γ : ℝ) (hγ : 0 < γ) (hmassart : ∀ x, γ / 2 ≤ |BayesScore η x|)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      2 * c ^ s * (γ / 2) ^ (1 - s) *
        (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) := by
  set K : ℝ := 2 * c ^ s * (γ / 2) ^ (1 - s) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  let D : X → Prop := fun x => (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
  let Z : X → ℝ := fun x => 2 * |BayesScore η x| * (if D x then (1 : ℝ) else 0)
  have hb_meas : Measurable (fun x => BayesScore η x) := by
    unfold BayesScore; fun_prop
  have hDmeas : MeasurableSet {x | D x} := by
    have h1 : MeasurableSet {x | h x < 0} := measurableSet_lt hh_meas measurable_const
    have h2 : MeasurableSet {x | 0 ≤ BayesScore η x} := measurableSet_le measurable_const hb_meas
    have h3 : MeasurableSet {x | 0 ≤ h x} := measurableSet_le measurable_const hh_meas
    have h4 : MeasurableSet {x | BayesScore η x < 0} := measurableSet_lt hb_meas measurable_const
    exact (h1.inter h2).union (h3.inter h4)
  have hZmeas : Measurable Z := by
    have : Measurable (fun x => if D x then (1 : ℝ) else 0) :=
      Measurable.ite hDmeas measurable_const measurable_const
    exact (measurable_const.mul hb_meas.abs).mul this
  have hb_le : ∀ x, |BayesScore η x| ≤ 1 / 2 := by
    intro x; unfold BayesScore; rw [abs_le]; constructor <;> linarith [(hη x).1, (hη x).2]
  have hZint : Integrable Z DX :=
    Integrable.of_bound hZmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        have := hb_le x
        have := abs_nonneg (BayesScore η x)
        simp only [Z, Real.norm_eq_abs]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have hR : ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) = ∫ x, Z x ∂DX := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    congr 1; funext x
    have := bayes_score_indicator_diff_eq_abs (h x) (BayesScore η x)
    simp only [Z, D]
    rw [mul_assoc, this]; ring
  have hpt : ∀ x, Z x ≤ K * (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x)) := by
    intro x
    have hex : 0 ≤ PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x) := by
      linarith [hΦstar_min x (h x)]
    by_cases hD : D x
    · have hZ : Z x = 2 * |BayesScore η x| := by simp only [Z, if_pos hD, mul_one]
      have hdis : h x * BayesScore η x ≤ 0 := by
        rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact mul_nonpos_of_nonpos_of_nonneg p1.le p2
        · exact mul_nonpos_of_nonneg_of_nonpos p1 p2.le
      have hΦ0 := phi_zero_le_phi_loss_of_disagreement η Φ hΦconv hΦmono x (hη x) (h x) hdis
      have hΦ00 : PhiLossPointwise η Φ x 0 = Φ 0 := by
        simp only [PhiLossPointwise, neg_zero]; ring
      set b := |BayesScore η x| with hbdef
      have hbpos : 0 < b := lt_of_lt_of_le (by positivity) (hmassart x)
      have hsplit : b = b ^ s * b ^ (1 - s) := by
        rw [← Real.rpow_add hbpos]; simp
      have hpow : b ^ (1 - s) ≤ (γ / 2) ^ (1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hmassart x) (by linarith)
      have hbs : b ^ s ≤ c ^ s * (PhiLossPointwise η Φ x (h x) -
          PhiLossPointwise η Φ x (hΦstar x)) := by
        have := hbound x
        rw [hΦ00] at this
        have hcs : 0 < c ^ s := by positivity
        calc b ^ s ≤ c ^ s * (Φ 0 - PhiLossPointwise η Φ x (hΦstar x)) := this
          _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hcs.le; linarith
      rw [hZ, hsplit]
      have h1 : 0 ≤ b ^ (1 - s) := by positivity
      have h2 : 0 ≤ b ^ s := by positivity
      calc 2 * (b ^ s * b ^ (1 - s)) ≤ 2 * ((c ^ s * (PhiLossPointwise η Φ x (h x) -
            PhiLossPointwise η Φ x (hΦstar x))) * (γ / 2) ^ (1 - s)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul hbs hpow h1 (by positivity)
        _ = K * (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x)) := by
            rw [hK]; ring
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      rw [hZ]; exact mul_nonneg hK0 hex
  rw [hR]
  unfold ExpectedPhiLoss
  rw [← integral_sub hh_int hΦstar_int, ← integral_const_mul]
  exact integral_mono hZint ((hh_int.sub hΦstar_int).const_mul K) hpt
