-- Prove2me | solution 1 for FoundationsRL.StatLearning.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:36:15.045702+00:00
-- url     : https://prove2.me/submissions/1cfc2654-9b24-4cf5-8cbe-7f5295df9922

import Mathlib
import Definitions.hex_24.hex_de.Def_HighDimStat_TailBounds_IsSubGaussian
open MeasureTheory ProbabilityTheory

namespace FoundationsRL.StatLearning.L23Aux

/-- Tail of the centered sample mean of i.i.d. copies of a variable whose centered version has a
sub-Gaussian mgf with parameter `c > 0`. -/
lemma mean_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (c : NNReal) (hc : 0 < (c : ℝ))
    (hZ : HasSubgaussianMGF (fun ω => Z ω - ∫ ω', Z ω' ∂μ) c μ)
    (T : ℕ) (hT : 0 < T) (Zs : Fin T → Ω → ℝ) (hindep : iIndepFun Zs μ)
    (hid : ∀ i, IdentDistrib (Zs i) Z μ μ) (u : ℝ) (hu : 0 ≤ u) :
    μ.real {ω | u ≤ (1 / (T : ℝ)) * ∑ i, Zs i ω - ∫ ω', Z ω' ∂μ} ≤
      Real.exp (-((T : ℝ) * u ^ 2 / (2 * c))) := by
  set m := ∫ ω', Z ω' ∂μ with hm
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin T)),
      HasSubgaussianMGF (fun ω => Zs i ω - m) c μ := by
    intro i _
    have hd : IdentDistrib (fun ω => Z ω - m) (fun ω => Zs i ω - m) μ μ :=
      ((hid i).comp (measurable_id.sub_const m)).symm
    exact hZ.congr_identDistrib hd
  have hind : iIndepFun (fun i ω => Zs i ω - m) μ :=
    hindep.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hi
  have htail := hsum.measure_ge_le (ε := (T : ℝ) * u) (by positivity)
  have hset : {ω | u ≤ (1 / (T : ℝ)) * ∑ i, Zs i ω - m} =
      {ω | (T : ℝ) * u ≤ ∑ i ∈ (Finset.univ : Finset (Fin T)), (Zs i ω - m)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hTpos.le
      rw [mul_sub, ← mul_assoc, mul_one_div_cancel hTpos.ne', one_mul] at this
      linarith
    · intro h
      have h2 : u ≤ (1 / (T : ℝ)) * ((T : ℝ) * u) := by
        rw [← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul]
      have h3 : (1 / (T : ℝ)) * ((T : ℝ) * u) ≤ (1 / (T : ℝ)) * (∑ i, Zs i ω - T * m) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : (1 / (T : ℝ)) * ((T : ℝ) * m) = m := by field_simp
      rw [mul_sub, h4] at h3
      linarith
  rw [hset]
  refine htail.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- A sub-Gaussian variable in the platform sense gives a Mathlib `HasSubgaussianMGF`. -/
lemma hasSubG_of_isSubGaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (σ : ℝ) (hsub : HighDimStat.TailBounds.IsSubGaussian Z μ σ) :
    HasSubgaussianMGF (fun ω => Z ω - ∫ ω', Z ω' ∂μ) ⟨σ ^ 2, sq_nonneg σ⟩ μ where
  integrable_exp_mul t := hsub.2.1 t
  mgf_le t := hsub.2.2 t

end FoundationsRL.StatLearning.L23Aux

open FoundationsRL.StatLearning.L23Aux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) (a b : ℝ) (hab : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc a b) :
    HighDimStat.TailBounds.IsSubGaussian Z μ ((b - a) / 2) ∧
    (∀ η : ℝ, Real.log (∫ ω, Real.exp (-η * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ) ≤ η ^ 2 * (b - a) ^ 2 / 8) ∧
    ∀ (T : ℕ) (hT : 0 < T) (Zs : Fin T → Ω → ℝ) (hindep : iIndepFun Zs μ) (hid : ∀ i, IdentDistrib (Zs i) Z μ μ)
      (δ : ℝ), 0 < δ → δ < 1 →
      1 - δ ≤ μ.real {ω | (1 / (T : ℝ)) * ∑ i, Zs i ω - ∫ ω', Z ω' ∂μ ≤
        (b - a) * Real.sqrt (Real.log (1 / δ) / (2 * (T : ℝ)))} := by
  have hab' : a ≤ b := by
    obtain ⟨ω, hω⟩ := hab.exists
    exact hω.1.trans hω.2
  have hint : Integrable Z μ := Integrable.of_mem_Icc a b hZ hab
  have h := hasSubgaussianMGF_of_mem_Icc hZ hab
  have hcoef : (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) = ((b - a) / 2) ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab')]
  have hmgf : ∀ t, ∫ ω, Real.exp (t * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ ≤
      Real.exp (((b - a) / 2) ^ 2 * t ^ 2 / 2) := by
    intro t
    have := h.mgf_le t
    rw [hcoef] at this
    exact this
  refine ⟨⟨hint, h.integrable_exp_mul, hmgf⟩, ?_, ?_⟩
  · intro η
    have hpos : 0 < ∫ ω, Real.exp (-η * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ :=
      integral_exp_pos (h.integrable_exp_mul (-η))
    rw [Real.log_le_iff_le_exp hpos]
    refine (hmgf (-η)).trans (le_of_eq ?_)
    congr 1; ring
  · intro T hT Zs hindep hid δ hδ0 hδ1
    set u := (b - a) * Real.sqrt (Real.log (1 / δ) / (2 * (T : ℝ))) with hu
    set s := {ω | (1 / (T : ℝ)) * ∑ i, Zs i ω - ∫ ω', Z ω' ∂μ ≤ u} with hs
    have hcompl : μ.real sᶜ ≤ δ := by
      rcases hab'.eq_or_lt with heq | hlt
      · subst heq
        have hEZ : ∫ ω', Z ω' ∂μ = a := by
          rw [integral_congr_ae (g := fun _ => a)]
          · simp
          · filter_upwards [hab] with ω hω
            exact le_antisymm hω.2 hω.1
        have hae : ∀ᵐ ω ∂μ, ∀ i, Zs i ω = a := by
          rw [ae_all_iff]; intro i
          filter_upwards [(hid i).symm.ae_snd measurableSet_Icc hab] with ω hω
          exact le_antisymm hω.2 hω.1
        have h0 : μ sᶜ = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hae] with ω hω
          have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
          simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hω, hEZ, hu, sub_self,
            zero_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          simp
        rw [measureReal_def, h0]
        simpa using hδ0.le
      · have hc : (0:ℝ) < (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) := by
          rw [hcoef]; have : 0 < b - a := sub_pos.2 hlt; positivity
        have ht := mean_tail μ Z _ hc h T hT Zs hindep hid u
          (mul_nonneg (sub_nonneg.2 hab') (Real.sqrt_nonneg _))
        have hL : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
        have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
        calc μ.real sᶜ ≤ μ.real {ω | u ≤ (1 / (T : ℝ)) * ∑ i, Zs i ω - ∫ ω', Z ω' ∂μ} :=
              measureReal_mono (fun ω hω => by
                simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
                exact hω.le)
          _ ≤ _ := ht
          _ = δ := by
            rw [hcoef]
            have hba : 0 < b - a := sub_pos.2 hlt
            have e : (T : ℝ) * u ^ 2 / (2 * ((b - a) / 2) ^ 2) = Real.log (1 / δ) := by
              rw [hu, mul_pow, Real.sq_sqrt (by positivity)]
              field_simp
            rw [e, Real.exp_neg, Real.exp_log (by positivity)]
            simp
    have h1 : μ.real (s ∪ sᶜ) ≤ μ.real s + μ.real sᶜ := measureReal_union_le _ _
    rw [Set.union_compl_self, probReal_univ] at h1
    linarith
