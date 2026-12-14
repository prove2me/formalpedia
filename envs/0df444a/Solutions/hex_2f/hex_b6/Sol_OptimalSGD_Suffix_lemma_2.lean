-- Prove2me | solution 1 for OptimalSGD.Suffix.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:24.705235+00:00
-- url     : https://prove2.me/submissions/8784d223-4c70-4ecc-be26-206c42a89003

import Definitions.hex_8e.hex_dd.Def_OptimalSGD_Suffix_Model
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

open MeasureTheory UnderstandingML OptimalSGD.Suffix
open scoped InnerProductSpace

private lemma norm_mean_sq_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {v : Z → Vec d} {G : ℝ}
    (hv : Integrable v D)
    (hb : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2) ∂D ≤ ENNReal.ofReal (G ^ 2)) :
    ‖∫ z, v z ∂D‖ ^ 2 ≤ G ^ 2 := by
  have hc : ConvexOn ℝ Set.univ (fun x : Vec d => ‖x‖ ^ 2) :=
    (convexOn_univ_norm (E := Vec d)).pow (fun x _ => norm_nonneg x) 2
  have hcont : Continuous (fun x : Vec d => ‖x‖ ^ 2) := continuous_norm.pow 2
  have hm : AEStronglyMeasurable (fun z => ‖v z‖ ^ 2) D :=
    hcont.comp_aestronglyMeasurable hv.1
  have hn : 0 ≤ᵐ[D] (fun z => ‖v z‖ ^ 2) := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun z => ‖v z‖ ^ 2) D :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hn).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  calc
    ‖∫ z, v z ∂D‖ ^ 2 ≤ ∫ z, ‖v z‖ ^ 2 ∂D :=
      hc.map_integral_le hcont.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hv hi
    _ ≤ G ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae hn hm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
        (ENNReal.toReal_ofReal (sq_nonneg G))

theorem solution
    {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (W : Set (Vec d)) (F : Vec d → ℝ) {lam : ℝ} (hlam : 0 < lam) (hF : StrongConvexOn W lam F)
    (D : Measure Z) [IsProbabilityMeasure D] (g : Vec d → Z → Vec d)
    (horacle : IsSubgradientOracleOn W F D g)
    (wstar : Vec d) (hwstar : wstar ∈ W) (hmin : ∀ w ∈ W, F wstar ≤ F w)
    {G : ℝ} (w : Vec d) (hw : w ∈ W)
    (hmoment : ∫⁻ z, ENNReal.ofReal (‖g w z‖ ^ 2) ∂D ≤ ENNReal.ofReal (G ^ 2)) :
    ‖w - wstar‖ ^ 2 ≤ 4 * G ^ 2 / lam ^ 2 := by
  obtain ⟨hint, hsub⟩ := horacle w hw
  have hmean : ‖oracleMean D g w‖ ^ 2 ≤ G ^ 2 := norm_mean_sq_le hint hmoment
  -- Add the two lower bounds for the midpoint value to cancel both endpoint values.
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := hF.1 hw hwstar hh hh hsum
  have hupper := hF.2 hw hwstar hh hh hsum
  simp only [smul_eq_mul] at hupper
  have hlower := hsub _ hmid
  rw [show (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • wstar - w =
      (-(1 / 2 : ℝ)) • (w - wstar) by module, real_inner_smul_left] at hlower
  have hbound : lam * ‖w - wstar‖ ^ 2 ≤ 2 * ⟪w - wstar, oracleMean D g w⟫_ℝ := by
    linarith only [hupper, hlower, hmin _ hmid]
  have hdist : ‖w - wstar‖ * lam ≤ 2 * ‖oracleMean D g w‖ := by
    rcases (norm_nonneg (w - wstar)).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
      positivity
    · apply le_of_mul_le_mul_left _ hpos
      linarith only [hbound, real_inner_le_norm (w - wstar) (oracleMean D g w)]
  apply (le_div_iff₀ (pow_pos hlam 2)).2
  have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hlam.le) hdist 2
  rw [mul_pow, mul_pow] at hsq
  linarith only [hsq, hmean]
