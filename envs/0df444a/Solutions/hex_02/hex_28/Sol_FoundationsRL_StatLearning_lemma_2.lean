-- Prove2me | solution 1 for FoundationsRL.StatLearning.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:34:55.54803+00:00
-- url     : https://prove2.me/submissions/ed25bbf4-0c8b-40a1-83a2-09d5ae06a8e6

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
    (Z : Ω → ℝ) (σ : ℝ) (hσ : 0 < σ) (hsub : HighDimStat.TailBounds.IsSubGaussian Z μ σ)
    (T : ℕ) (hT : 0 < T) (Zs : Fin T → Ω → ℝ) (hindep : iIndepFun Zs μ)
    (hid : ∀ i, IdentDistrib (Zs i) Z μ μ) (u : ℝ) (hu : 0 ≤ u) :
    μ.real {ω | u ≤ (1 / (T : ℝ)) * ∑ i, Zs i ω - ∫ ω', Z ω' ∂μ} ≤
      Real.exp (-((T : ℝ) * u ^ 2 / (2 * σ ^ 2))) :=
  mean_tail μ Z ⟨σ ^ 2, sq_nonneg σ⟩ (by show (0:ℝ) < σ ^ 2; positivity)
    (hasSubG_of_isSubGaussian μ Z σ hsub) T hT Zs hindep hid u hu
