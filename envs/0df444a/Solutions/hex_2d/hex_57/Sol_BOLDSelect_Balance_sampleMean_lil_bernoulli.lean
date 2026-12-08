-- Prove2me | solution 1 for BOLDSelect.Balance.sampleMean_lil_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T17:59:43.184096+00:00
-- url     : https://prove2.me/submissions/1fccad6a-fc8b-4133-b70a-5e9799ef5532

import Mathlib
import Definitions.hex_89.hex_be.Def_AzumaWeightedSums_IteratedLog_ClassG
import Definitions.hex_a9.hex_29.Def_AzumaWeightedSums_IteratedLog_WeightedSums
import Theorems.hex_3c.hex_81.Thm_AzumaWeightedSums_IteratedLog_theorem2_limsup_le_one

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace BOLDSelect.Balance

noncomputable def lbMeas (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - c) • Measure.dirac (0 : ℝ) + ENNReal.ofReal c • Measure.dirac (1 : ℝ)

lemma lbMeas_prob (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) : IsProbabilityMeasure (lbMeas c) := by
  constructor
  simp only [lbMeas, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hc.2]) hc.1]
  simp

lemma lbMeas_integral (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (f : ℝ → ℝ) :
    ∫ ω, f ω ∂(lbMeas c) = (1 - c) * f 0 + c * f 1 := by
  have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable f (r • Measure.dirac a) := fun a r hr =>
    (integrable_dirac (by simp)).smul_measure hr
  unfold lbMeas
  rw [integral_add_measure (hi 0 _ ENNReal.ofReal_ne_top) (hi 1 _ ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal (by linarith [hc.2]), ENNReal.toReal_ofReal hc.1]
  simp [smul_eq_mul]

lemma ber_hoeffding_aux (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (γ : ℝ) :
    Real.log (1 - c + c * Real.exp γ) ≤ c * γ + γ ^ 2 / 8 := by
  have := lbMeas_prob c hc
  have hae : ∀ᵐ ω ∂(lbMeas c), (id ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    unfold lbMeas
    rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Icc (a := (0:ℝ)) (b := 1))).2
        (by simp)) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Icc (a := (0:ℝ)) (b := 1))).2
        (by simp)) _
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := lbMeas c) (X := id) aemeasurable_id hae).mgf_le γ
  have hm : (lbMeas c)[id] = c := by
    rw [lbMeas_integral c hc]; simp
  rw [hm] at h
  unfold mgf at h
  rw [lbMeas_integral c hc] at h
  have hn : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1/4 : ℝ≥0) := by
    rw [sub_zero, nnnorm_one]; norm_num
  rw [hn] at h
  simp only [id] at h
  have e1 : γ * (0 - c) = -(c * γ) := by ring
  have e2 : γ * (1 - c) = γ + -(c * γ) := by ring
  have e3 : ((1/4 : ℝ≥0) : ℝ) * γ ^ 2 / 2 = γ ^ 2 / 8 := by push_cast; ring
  rw [e1, e2, e3, Real.exp_add] at h
  have hpos : 0 < 1 - c + c * Real.exp γ := by
    rcases eq_or_lt_of_le hc.1 with h0 | h0
    · rw [← h0]; norm_num
    · have := Real.exp_pos γ
      nlinarith [mul_pos h0 this, hc.2]
  rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
  have hE := Real.exp_pos (c * γ)
  have hinv : Real.exp (-(c * γ)) * Real.exp (c * γ) = 1 := by
    rw [← Real.exp_add]; simp
  have : (1 - c + c * Real.exp γ) * Real.exp (-(c * γ)) ≤ Real.exp (γ ^ 2 / 8) := by
    nlinarith [h]
  calc 1 - c + c * Real.exp γ
      = (1 - c + c * Real.exp γ) * Real.exp (-(c * γ)) * Real.exp (c * γ) := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ Real.exp (γ ^ 2 / 8) * Real.exp (c * γ) := mul_le_mul_of_nonneg_right this hE.le
    _ = Real.exp (c * γ) * Real.exp (γ ^ 2 / 8) := mul_comm _ _

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (Y : ℕ → Ω → ℝ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P)
    (hlaw : ∀ k, P.map (Y k) =
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, Y j ω) / k - p|
        ≤ (1 + ε) * Real.sqrt (Real.log (Real.log k) / (2 * k)) := by
  set B : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal p • Measure.dirac (1 : ℝ) with hB
  set s : ℝ := 1 / 2 with hs
  have hs0 : 0 < s := by norm_num [hs]
  have hiB : ∀ g : ℝ → ℝ, Integrable g B := by
    intro g
    have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable g (r • Measure.dirac a) := fun a r hr =>
      (integrable_dirac (by simp)).smul_measure hr
    exact (hi 0 _ ENNReal.ofReal_ne_top).add_measure (hi 1 _ ENNReal.ofReal_ne_top)
  have hBint : ∀ g : ℝ → ℝ, ∫ y, g y ∂B = (1 - p) * g 0 + p * g 1 := by
    intro g
    have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable g (r • Measure.dirac a) := fun a r hr =>
      (integrable_dirac (by simp)).smul_measure hr
    rw [hB, integral_add_measure (hi 0 _ ENNReal.ofReal_ne_top) (hi 1 _ ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal hp.1]
    simp [smul_eq_mul]
  let x : ℕ → Ω → ℝ := fun n ω => (Y (n - 1) ω - p) / s
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun n => ⨆ k ∈ {k : ℕ | k < n}, MeasurableSpace.comap (Y k) inferInstance
      mono' := fun i j hij => biSup_mono (fun k hk => lt_of_lt_of_le hk hij)
      le' := fun n => iSup₂_le (fun k _ => (hY k).comap_le) }
  have hindep : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P := by
    intro k
    have h := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap (Y j) inferInstance)
      (fun j => (hY j).comap_le) hind (S := {k}) (T := {j : ℕ | j < k})
      (by simp)
    rwa [iSup_singleton] at h
  -- conditional expectations of functions of `Y k` given the past
  have hce : ∀ k (f : ℝ → ℝ), Measurable f →
      P[fun ω => f (Y k ω) | ℱ k] =ᵐ[P] fun _ => P[fun ω => f (Y k ω)] := by
    intro k f hf
    exact condExp_indep_eq (hY k).comap_le (ℱ.le k)
      ((hf.comp (comap_measurable (Y k))).stronglyMeasurable) (hindep k)
  have hint : ∀ k (g : ℝ → ℝ), Measurable g →
      ∫ ω, g (Y k ω) ∂P = ∫ y, g y ∂B := by
    intro k g hg
    rw [← hlaw k, integral_map (hY k).aemeasurable hg.aestronglyMeasurable]
  have hintg : ∀ k (g : ℝ → ℝ), Measurable g → Integrable g B →
      Integrable (fun ω => g (Y k ω)) P := by
    intro k g hg hgi
    rw [← hlaw k] at hgi
    exact (integrable_map_measure hg.aestronglyMeasurable (hY k).aemeasurable).1 hgi
  have hid : Integrable (fun y : ℝ => y) B := hiB _
  have hexp : ∀ t : ℝ, Integrable (fun y : ℝ => Real.exp (t * ((y - p) / s))) B := fun t => hiB _
  have hmgf : ∀ t : ℝ, ∫ y, Real.exp (t * ((y - p) / s)) ∂B ≤ Real.exp (t ^ 2 / 2) := by
    intro t
    rw [hBint]
    have hH := ber_hoeffding_aux p hp (2 * t)
    have e0 : (1 - p) * Real.exp (t * ((0 - p) / s)) + p * Real.exp (t * ((1 - p) / s)) =
        Real.exp (-(2 * t * p)) * (1 - p + p * Real.exp (2 * t)) := by
      have a1 : t * ((0 - p) / s) = -(2 * t * p) := by rw [hs]; ring
      have a2 : t * ((1 - p) / s) = -(2 * t * p) + 2 * t := by rw [hs]; ring
      rw [a1, a2, Real.exp_add]; ring
    rw [e0]
    have hpos : 0 < 1 - p + p * Real.exp (2 * t) := by
      have := Real.exp_pos (2 * t)
      rcases eq_or_lt_of_le hp.1 with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith [mul_pos h0 this, hp.2]
    have h2 : 1 - p + p * Real.exp (2 * t) ≤ Real.exp (p * (2 * t) + (2 * t) ^ 2 / 8) :=
      (Real.log_le_iff_le_exp hpos).1 hH
    calc Real.exp (-(2 * t * p)) * (1 - p + p * Real.exp (2 * t))
        ≤ Real.exp (-(2 * t * p)) * Real.exp (p * (2 * t) + (2 * t) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hG : AzumaWeightedSums.IteratedLog.IsCondSubgaussianOne P ℱ x := by
    refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, fun n hn t => ?_, fun n hn t => ?_⟩
    · have hle : MeasurableSpace.comap (Y (n - 1)) inferInstance ≤ ℱ n :=
        le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | k < n}) =>
          MeasurableSpace.comap (Y k) inferInstance) (n - 1) (by simp; omega)
      exact (((comap_measurable (Y (n - 1))).mono hle le_rfl).sub_const p).div_const s
        |>.stronglyMeasurable
    · exact hintg (n - 1) (fun y => (y - p) / s) (by fun_prop) (hiB _)
    · have h := hce (n - 1) (fun y => (y - p) / s) (by fun_prop)
      refine h.trans (ae_of_all _ (fun ω => ?_))
      simp only [Pi.zero_apply]
      rw [hint (n - 1) (fun y => (y - p) / s) (by fun_prop), hBint]
      ring
    · exact hintg (n - 1) (fun y => Real.exp (t * ((y - p) / s))) (by fun_prop) (hexp t)
    · have h := hce (n - 1) (fun y => Real.exp (t * ((y - p) / s))) (by fun_prop)
      refine h.trans_le (ae_of_all _ (fun ω => ?_))
      simp only
      rw [hint (n - 1) (fun y => Real.exp (t * ((y - p) / s))) (by fun_prop)]
      exact hmgf t
  have hsq : ∀ n, AzumaWeightedSums.IteratedLog.sqWeightSum (fun _ => (1 : ℝ)) n = n := by
    intro n; simp [AzumaWeightedSums.IteratedLog.sqWeightSum]
  have hws : ∀ n ω, AzumaWeightedSums.IteratedLog.weightedSum (fun _ => (1 : ℝ)) x n ω =
      ((∑ j ∈ Finset.range n, Y j ω) - n * p) / s := by
    intro n ω
    simp only [AzumaWeightedSums.IteratedLog.weightedSum, one_mul, x]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]; push_cast; ring
  have hA := AzumaWeightedSums.IteratedLog.theorem2_limsup_le_one hG (fun _ => (1 : ℝ))
    (by
      simp only [hsq, one_pow]
      exact tendsto_one_div_atTop_nhds_zero_nat)
    (by simp only [hsq]; exact tendsto_natCast_atTop_atTop) ε hε
  filter_upwards [hA] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  rw [hws, hsq] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set L := Real.log (Real.log n)
  have heq : (∑ j ∈ Finset.range n, Y j ω) / n - p =
      s * (((∑ j ∈ Finset.range n, Y j ω) - n * p) / s) / n := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos hnpos]
  have hR : Real.sqrt (L / (2 * n)) = s * Real.sqrt (2 * n * L) / n := by
    rw [show (L / (2 * n)) = ((1 / 2 : ℝ) ^ 2 * (2 * n * L)) / (n : ℝ) ^ 2 by
      field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hnpos.le,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hR, div_le_iff₀ hnpos]
  have := mul_le_mul_of_nonneg_left hn hs0.le
  calc s * |((∑ j ∈ Finset.range n, Y j ω) - n * p) / s|
      ≤ s * ((1 + ε) * Real.sqrt (2 * n * L)) := this
    _ = (1 + ε) * (s * Real.sqrt (2 * n * L) / n) * n := by field_simp


