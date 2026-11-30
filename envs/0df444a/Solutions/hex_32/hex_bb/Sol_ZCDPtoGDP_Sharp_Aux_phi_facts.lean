-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.phi_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:25.915139+00:00
-- url     : https://prove2.me/submissions/c06af325-bf2f-4b7e-9a27-a07f14bb420e

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_f6.hex_5a.Thm_BlackScholesModel_gaussianReal_Iic_eq_stdNormalCDF
import Theorems.hex_f6.hex_dd.Thm_BlackScholesModel_stdNormalCDF_hasDerivAt
import Theorems.hex_58.hex_7b.Thm_BlackScholesModel_stdNormalCDF_neg
import Theorems.hex_fc.hex_60.Thm_BlackScholesModel_stdNormalCDF_tail_limits
import Theorems.hex_9b.hex_54.Thm_BlackScholesModel_stdNormalCDF_upper_tail_le_pdf

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_PHI
open ZCDPtoGDP.Sharp

lemma bridge : stdNormalCDF = BlackScholesModel.stdNormalCDF := by
  funext x
  rw [stdNormalCDF, cdf_eq_real, BlackScholesModel.gaussianReal_Iic_eq_stdNormalCDF]

lemma deriv' (x : ℝ) : HasDerivAt stdNormalCDF
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) x := by
  rw [bridge]
  have h := BlackScholesModel.stdNormalCDF_hasDerivAt x
  simpa [BlackScholesModel.stdNormalPDF, one_div] using h

lemma smono : StrictMono stdNormalCDF :=
  strictMono_of_hasDerivAt_pos deriv' (fun x => by positivity)

lemma cont : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.2 fun x => (deriv' x).continuousAt

lemma nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := by
  rw [stdNormalCDF]; exact cdf_nonneg _ _

lemma le1 (x : ℝ) : stdNormalCDF x ≤ 1 := by
  rw [stdNormalCDF]; exact cdf_le_one _ _

lemma pos01 (x : ℝ) : 0 < stdNormalCDF x ∧ stdNormalCDF x < 1 :=
  ⟨lt_of_le_of_lt (nonneg (x - 1)) (smono (by linarith)),
   lt_of_lt_of_le (smono (by linarith : x < x + 1)) (le1 _)⟩

lemma neg' (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  rw [bridge]; exact BlackScholesModel.stdNormalCDF_neg x

lemma top' : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have : stdNormalCDF = fun x => cdf (gaussianReal 0 1) x := rfl
  rw [this]; exact tendsto_cdf_atTop _

lemma bot' : Tendsto stdNormalCDF atBot (𝓝 0) := by
  have : stdNormalCDF = fun x => cdf (gaussianReal 0 1) x := rfl
  rw [this]; exact tendsto_cdf_atBot _

lemma q_cdf (x : ℝ) : stdNormalQuantile (stdNormalCDF x) = x := by
  unfold stdNormalQuantile
  have : {y : ℝ | stdNormalCDF x ≤ stdNormalCDF y} = Set.Ici x := by
    ext y; simp [smono.le_iff_le]
  rw [this, csInf_Ici]

lemma exists_eq (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : ∃ c, stdNormalCDF c = p := by
  obtain ⟨a, ha⟩ := (bot'.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := (top'.eventually (lt_mem_nhds h1)).exists
  exact intermediate_value_univ a b cont ⟨ha.le, hb.le⟩

lemma cdf_q (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : stdNormalCDF (stdNormalQuantile p) = p := by
  obtain ⟨c, rfl⟩ := exists_eq p h0 h1
  rw [q_cdf]

end ZG_PHI

open ZCDPtoGDP.Sharp ZG_PHI in
theorem solution :
    (∀ x : ℝ, HasDerivAt stdNormalCDF
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) x) ∧
    StrictMono stdNormalCDF ∧
    (∀ x : ℝ, 0 < stdNormalCDF x ∧ stdNormalCDF x < 1) ∧
    (∀ x : ℝ, stdNormalCDF (-x) = 1 - stdNormalCDF x) ∧
    Tendsto stdNormalCDF atTop (𝓝 1) ∧ Tendsto stdNormalCDF atBot (𝓝 0) ∧
    (∀ p : ℝ, 0 < p → p < 1 → stdNormalCDF (stdNormalQuantile p) = p) ∧
    (∀ x : ℝ, stdNormalQuantile (stdNormalCDF x) = x) ∧
    (∀ p : ℝ, 0 < p → p < 1 → stdNormalQuantile (1 - p) = - stdNormalQuantile p) ∧
    StrictMonoOn stdNormalQuantile (Set.Ioo 0 1) ∧
    (∀ x : ℝ, 0 ≤ x → 1 - stdNormalCDF x ≤ Real.exp (-x ^ 2 / 2)) := by
  refine ⟨deriv', smono, pos01, neg', top', bot', cdf_q, q_cdf, ?_, ?_, ?_⟩
  · intro p h0 h1
    obtain ⟨c, rfl⟩ := exists_eq p h0 h1
    rw [← neg', q_cdf, q_cdf]
  · intro p hp q hq hpq
    rw [← smono.lt_iff_lt, cdf_q p hp.1 hp.2, cdf_q q hq.1 hq.2]; exact hpq
  · intro x hx
    rcases le_or_gt 1 x with h1 | h1
    · have h := (BlackScholesModel.stdNormalCDF_upper_tail_le_pdf x h1).2
      rw [bridge]
      refine h.trans ?_
      unfold BlackScholesModel.stdNormalPDF
      have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
      have he : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
      calc 1 / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2)
          ≤ 1 * Real.exp (-x ^ 2 / 2) := by
            gcongr; rw [div_le_one (by linarith)]; exact hs
        _ = _ := one_mul _
    · have h0 : stdNormalCDF 0 = 1 / 2 := by
        have := neg' 0; rw [neg_zero] at this; linarith
      have hm : stdNormalCDF 0 ≤ stdNormalCDF x := smono.monotone hx
      have he := Real.add_one_le_exp (-x ^ 2 / 2)
      nlinarith
