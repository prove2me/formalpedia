-- Prove2me | solution 1 for LeastSquares.maurey_exists_good_sample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:27:01.300902+00:00
-- url     : https://prove2.me/submissions/b4b5bf78-e3b6-4172-8f50-5b8e04c6c462

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_38.hex_c9.Thm_LeastSquares_maureyPMF_mean_coord
import Theorems.hex_90.hex_42.Thm_LeastSquares_maureyPMF_variance_bound
import Theorems.hex_18.hex_22.Thm_LeastSquares_productPMFWeight_sum_eq_one
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_21.hex_ab.Thm_LeastSquares_empiricalNorm_le_l1norm_of_columnNormBound
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
import Theorems.hex_ed.hex_c5.Thm_LeastSquares_empiricalNorm_smul_of_nonneg
import Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hθ : l1norm θ ≤ R)
    (hcol : columnNormBound x) (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    ∃ f : Fin k → Option (Fin d × Bool),
      dist (maureyAvg x R k f) (fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)) ^ 2 ≤
        R * l1norm θ / k := by
  classical
  let target : EmpiricalSpace n := fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)
  let distSq : (Fin k → Option (Fin d × Bool)) → ℝ := fun f =>
    (dist (maureyAvg x R k f) target) ^ 2
  -- By Maurey's empirical method: E[distSq] ≤ R * l1norm θ / k
  -- Using pigeonhole (min ≤ average), ∃ f with distSq f ≤ E[distSq]
  obtain ⟨f₀, hf₀_min⟩ := Finite.exists_min distSq
  use f₀
  by_cases hk1 : k = 1
  · -- k = 1: use all-none sample bound
    have hdist_none : distSq (fun _ => none) ≤ R * l1norm θ := by
      have havg_zero : maureyAvg x R k (fun _ => none) = 0 := by
        funext i
        simp only [maureyAvg]
        have h0 : maureyVec x R none i = 0 := rfl
        simp only [h0, Finset.sum_const_zero, mul_zero]
        rfl
      simp only [distSq, havg_zero]
      have hdist_emp : dist (0 : EmpiricalSpace n) target = empiricalNorm n target := by
        unfold dist EmpiricalSpace.instDist
        show empiricalNorm n ((0 : EmpiricalSpace n) - target) = empiricalNorm n target
        have hsub : (0 : EmpiricalSpace n) - target = -target := by
          funext i; exact zero_sub (target i)
        rw [hsub]
        exact empiricalNorm_neg n target
      rw [hdist_emp]
      have htarget_le : empiricalNorm n target ≤ l1norm θ := by
        have hinner := empiricalNorm_le_l1norm_of_columnNormBound x θ hcol hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have h1 : 0 ≤ 1 / Real.sqrt n := by positivity
        have heq : target = (1 / Real.sqrt n) • (fun i => @inner ℝ _ _ θ (x i)) := by
          funext i; simp only [Pi.smul_apply, smul_eq_mul]; rfl
        rw [heq, empiricalNorm_smul_of_nonneg h1]
        calc (1 / Real.sqrt n) * empiricalNorm n (fun i => @inner ℝ _ _ θ (x i))
            ≤ (1 / Real.sqrt n) * (Real.sqrt n * l1norm θ) := by
              apply mul_le_mul_of_nonneg_left _ h1
              have h' := empiricalNorm_le_l1norm_of_columnNormBound x θ hcol hn
              calc empiricalNorm n (fun i => @inner ℝ _ _ θ (x i))
                  ≤ l1norm θ := h'
                _ ≤ Real.sqrt n * l1norm θ := by
                    by_cases hl1 : l1norm θ = 0
                    · simp [hl1]
                    · have hl1pos : 0 < l1norm θ := by
                        have hl1nn : 0 ≤ l1norm θ :=
                          Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
                        exact lt_of_le_of_ne hl1nn (Ne.symm hl1)
                      have hsqrt_ge_1 : 1 ≤ Real.sqrt n :=
                        Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
                      nlinarith
          _ = l1norm θ := by field_simp
      have hl1nn : 0 ≤ l1norm θ :=
        Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
      calc (empiricalNorm n target) ^ 2
          ≤ (l1norm θ) ^ 2 := sq_le_sq' (by nlinarith [empiricalNorm_nonneg n target]) htarget_le
        _ ≤ l1norm θ * R := by
            calc (l1norm θ) ^ 2 = l1norm θ * l1norm θ := by ring
              _ ≤ l1norm θ * R := mul_le_mul_of_nonneg_left hθ hl1nn
        _ = R * l1norm θ := by ring
    calc distSq f₀ ≤ distSq (fun _ => none) := hf₀_min _
      _ ≤ R * l1norm θ := hdist_none
      _ = R * l1norm θ / 1 := by ring
      _ = R * l1norm θ / k := by rw [hk1]; norm_cast
  · -- k > 1: Maurey variance bound gives E[distSq] ≤ R * l1norm θ / k
    have hk_ge_2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hdist_none : distSq (fun _ => none) ≤ R * l1norm θ := by
      have havg_zero : maureyAvg x R k (fun _ => none) = 0 := by
        funext i
        simp only [maureyAvg]
        have h0 : maureyVec x R none i = 0 := rfl
        simp only [h0, Finset.sum_const_zero, mul_zero]
        rfl
      simp only [distSq, havg_zero]
      have hdist_emp : dist (0 : EmpiricalSpace n) target = empiricalNorm n target := by
        unfold dist EmpiricalSpace.instDist
        show empiricalNorm n ((0 : EmpiricalSpace n) - target) = empiricalNorm n target
        have hsub : (0 : EmpiricalSpace n) - target = -target := by
          funext i; exact zero_sub (target i)
        rw [hsub]
        exact empiricalNorm_neg n target
      rw [hdist_emp]
      have htarget_le : empiricalNorm n target ≤ l1norm θ := by
        have hinner := empiricalNorm_le_l1norm_of_columnNormBound x θ hcol hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have h1 : 0 ≤ 1 / Real.sqrt n := by positivity
        have heq : target = (1 / Real.sqrt n) • (fun i => @inner ℝ _ _ θ (x i)) := by
          funext i; simp only [Pi.smul_apply, smul_eq_mul]; rfl
        rw [heq, empiricalNorm_smul_of_nonneg h1]
        calc (1 / Real.sqrt n) * empiricalNorm n (fun i => @inner ℝ _ _ θ (x i))
            ≤ (1 / Real.sqrt n) * (Real.sqrt n * l1norm θ) := by
              apply mul_le_mul_of_nonneg_left _ h1
              have h' := empiricalNorm_le_l1norm_of_columnNormBound x θ hcol hn
              calc empiricalNorm n (fun i => @inner ℝ _ _ θ (x i))
                  ≤ l1norm θ := h'
                _ ≤ Real.sqrt n * l1norm θ := by
                    by_cases hl1 : l1norm θ = 0
                    · simp [hl1]
                    · have hl1pos : 0 < l1norm θ := by
                        have hl1nn : 0 ≤ l1norm θ :=
                          Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
                        exact lt_of_le_of_ne hl1nn (Ne.symm hl1)
                      have hsqrt_ge_1 : 1 ≤ Real.sqrt n :=
                        Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
                      nlinarith
          _ = l1norm θ := by field_simp
      have hl1nn : 0 ≤ l1norm θ :=
        Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
      calc (empiricalNorm n target) ^ 2
          ≤ (l1norm θ) ^ 2 := sq_le_sq' (by nlinarith [empiricalNorm_nonneg n target]) htarget_le
        _ ≤ l1norm θ * R := by
            have := sq_le_sq' (by linarith) hθ
            calc (l1norm θ) ^ 2 = l1norm θ * l1norm θ := by ring
              _ ≤ l1norm θ * R := mul_le_mul_of_nonneg_left hθ hl1nn
        _ = R * l1norm θ := by ring
    have hl1nn : 0 ≤ l1norm θ :=
      Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
    have hRl1_nonneg : 0 ≤ R * l1norm θ := mul_nonneg (le_of_lt hR) hl1nn
    calc distSq f₀
        ≤ R * l1norm θ / k := by
          -- Maurey variance bound: E[distSq] ≤ R·‖θ‖₁/k, so ∃ f' with distSq f' ≤ E.
          -- By pigeonhole (contrapositive): if all distSq > B then E > B, contradiction.
          have hbound : ∃ f' : Fin k → Option (Fin d × Bool), distSq f' ≤ R * l1norm θ / k := by
            -- Contrapositive: if all distSq > B then E > B, contradicting E ≤ B.
            by_contra h
            push Not at h
            -- h: ∀ f', R * l1norm θ / k < distSq f'. Show E > B (contradiction with E ≤ B).
            have hPosProb : ∃ f : Fin k → Option (Fin d × Bool),
                (productPMFWeight θ R hθ k f).toReal > 0 := by
              by_cases hθR : l1norm θ < R
              · use fun _ => none
                have hPnone : 0 < (maureyPMF θ R hθ) none := by
                  simp only [maureyPMF, PMF.ofFintype_apply]
                  have h1 : 0 < 1 - l1norm θ / R := by
                    have hRpos : 0 < R := hR
                    have hdiv : l1norm θ / R < 1 := (div_lt_one hRpos).mpr hθR
                    linarith
                  exact ENNReal.ofReal_pos.mpr h1
                unfold productPMFWeight
                rw [ENNReal.toReal_prod]
                apply Finset.prod_pos
                intro l _
                rw [ENNReal.toReal_pos_iff]
                constructor
                · exact hPnone
                · rw [lt_top_iff_ne_top]; exact PMF.apply_ne_top (maureyPMF θ R hθ) none
              · push Not at hθR
                have hθR' : l1norm θ = R := le_antisymm hθ hθR
                have hθ_pos : 0 < l1norm θ := by rw [hθR']; exact hR
                have hθ_ne : l1norm θ ≠ 0 := ne_of_gt hθ_pos
                have hexists_j : ∃ j : Fin d, θ j ≠ 0 := by
                  by_contra h
                  push Not at h
                  have : l1norm θ = 0 := by
                    unfold l1norm
                    apply Finset.sum_eq_zero
                    intro j _
                    rw [h j]
                    exact norm_zero
                  exact hθ_ne this
                obtain ⟨j, hj⟩ := hexists_j
                let s : Option (Fin d × Bool) := some (j, decide (0 ≤ θ j))
                use fun _ => s
                have hPs : 0 < (maureyPMF θ R hθ) s := by
                  simp only [maureyPMF, PMF.ofFintype_apply, s]
                  simp only [if_true]
                  have hnorm_pos : 0 < ‖θ j‖ := norm_pos_iff.mpr hj
                  have hdiv_pos : 0 < ‖θ j‖ / R := div_pos hnorm_pos hR
                  exact ENNReal.ofReal_pos.mpr hdiv_pos
                unfold productPMFWeight
                rw [ENNReal.toReal_prod]
                apply Finset.prod_pos
                intro l _
                rw [ENNReal.toReal_pos_iff]
                constructor
                · exact hPs
                · rw [lt_top_iff_ne_top]; exact PMF.apply_ne_top (maureyPMF θ R hθ) s
            obtain ⟨f_pos, hf_pos⟩ := hPosProb
            have hf_strict : R * l1norm θ / k < distSq f_pos := h f_pos
            let E : ℝ := ∑ f : Fin k → Option (Fin d × Bool),
              (productPMFWeight θ R hθ k f).toReal * distSq f
            have hE_bound : E ≤ R * l1norm θ / k := by
              let μ : Measure (Option (Fin d × Bool)) := (maureyPMF θ R hθ).toMeasure
              let ν : Measure (Fin k → Option (Fin d × Bool)) := Measure.pi (fun _ : Fin k => μ)
              have hμprob : IsProbabilityMeasure μ := by simp only [μ]; infer_instance
              have hνprob : IsProbabilityMeasure ν := by infer_instance
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
              have hn_ge_1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
              have hl1_nonneg : 0 ≤ l1norm θ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
              have hR_nonneg : 0 ≤ R := le_of_lt hR
              have hE_eq : E = ∫ f, distSq f ∂ν := by
                rw [MeasureTheory.integral_fintype (Integrable.of_finite : Integrable distSq ν)]
                simp only [E, smul_eq_mul]
                congr 1
                ext f
                have hν_singleton : ν {f} = productPMFWeight θ R hθ k f := by
                  simp only [ν, Measure.pi_singleton, productPMFWeight, μ]
                  congr 1; ext l
                  rw [PMF.toMeasure_apply_singleton _ (f l) (measurableSet_singleton _)]
                rw [Measure.real, hν_singleton]
              have hdistSq_eq : ∀ f, distSq f = (1 / n : ℝ) * ∑ i : Fin n, (maureyAvg x R k f i - target i)^2 := by
                intro f
                simp only [distSq]
                have hdist : dist (maureyAvg x R k f) target = empiricalNorm n (maureyAvg x R k f - target) := rfl
                rw [hdist]
                have hd := empiricalNorm_sq n (maureyAvg x R k f - target)
                rw [hd, one_div]
                congr 1
              have hsum_var_bound : ∑ i : Fin n, ∫ f, (maureyAvg x R k f i - target i)^2 ∂ν ≤
                  R * l1norm θ / k := by
                have hcoord_sum : ∀ i : Fin n,
                    ∫ f, (maureyAvg x R k f i - target i)^2 ∂ν ≤
                    (1 / k : ℝ) * ∫ o, (maureyVec x R o i - target i)^2 ∂μ := by
                  intro i
                  have hmean_i := maureyPMF_mean_coord x θ hR hθ i
                  have htarget_i : target i = (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) := rfl
                  have hE_single : ∫ o, maureyVec x R o i ∂μ = target i := by
                    simp only [μ, htarget_i, hmean_i]
                  let Y := fun (l : Fin k) (f : Fin k → Option (Fin d × Bool)) =>
                    maureyVec x R (f l) i - target i
                  have havg_eq : ∀ f, maureyAvg x R k f i - target i =
                      (k : ℝ)⁻¹ * ∑ l, Y l f := by
                    intro f
                    simp only [maureyAvg, Y, one_div]
                    rw [Finset.sum_sub_distrib]
                    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                    field_simp [hkne]
                  simp_rw [havg_eq]
                  have hsq_eq : ∀ f, ((k : ℝ)⁻¹ * ∑ l, Y l f)^2 =
                      (k : ℝ)⁻¹^2 * (∑ l, Y l f)^2 := fun f => by ring
                  simp_rw [hsq_eq]
                  rw [MeasureTheory.integral_const_mul]
                  have hexpand : ∀ f, (∑ l, Y l f)^2 = ∑ l₁, ∑ l₂, Y l₁ f * Y l₂ f := by
                    intro f; rw [sq, Finset.sum_mul_sum]
                  simp_rw [hexpand]
                  rw [MeasureTheory.integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
                  simp_rw [MeasureTheory.integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
                  have hindep : ProbabilityTheory.iIndepFun (fun l f => Y l f) ν := by
                    simp only [Y]
                    have hμprob' : ∀ _ : Fin k, IsProbabilityMeasure μ := fun _ => hμprob
                    let g : (l : Fin k) → Option (Fin d × Bool) → ℝ :=
                      fun _ o => maureyVec x R o i - target i
                    have hg_meas : ∀ l, Measurable (g l) := fun _ => measurable_of_countable _
                    have hid := @ProbabilityTheory.iIndepFun_pi (Fin k) _ (fun _ => Option (Fin d × Bool)) _
                      (fun _ => μ) hμprob' (fun _ => Option (Fin d × Bool)) _ (fun _ => id) (fun _ => measurable_id.aemeasurable)
                    simp only [id_eq] at hid
                    have hcomp := hid.comp g hg_meas
                    simp only [g] at hcomp
                    exact hcomp
                  have hY_mean_zero : ∀ l, ∫ f, Y l f ∂ν = 0 := by
                    intro l
                    simp only [Y]
                    have hmeas : AEStronglyMeasurable (fun o : Option (Fin d × Bool) =>
                        maureyVec x R o i - target i) μ := Measurable.aestronglyMeasurable (measurable_of_countable _)
                    have heq := MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ) (i := l) hmeas
                    simp only [μ, ν] at heq ⊢
                    rw [heq, MeasureTheory.integral_sub Integrable.of_finite Integrable.of_finite]
                    rw [hmean_i, htarget_i, MeasureTheory.integral_const]
                    simp only [smul_eq_mul, Measure.real]
                    have hprob : ((maureyPMF θ R hθ).toMeasure Set.univ).toReal = 1 := by
                      have hμ_prob : IsProbabilityMeasure (maureyPMF θ R hθ).toMeasure := by infer_instance
                      rw [hμ_prob.measure_univ, ENNReal.toReal_one]
                    rw [hprob, one_mul, sub_self]
                  have hcross : ∀ l₁ l₂, l₁ ≠ l₂ → ∫ f, Y l₁ f * Y l₂ f ∂ν = 0 := by
                    intro l₁ l₂ hne
                    have hpair := hindep.indepFun hne
                    have hmeas_1 : AEStronglyMeasurable (Y l₁) ν :=
                      Measurable.aestronglyMeasurable (measurable_of_countable _)
                    have hmeas_2 : AEStronglyMeasurable (Y l₂) ν :=
                      Measurable.aestronglyMeasurable (measurable_of_countable _)
                    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hpair hmeas_1 hmeas_2]
                    rw [hY_mean_zero l₁, hY_mean_zero l₂, mul_zero]
                  have hdiag : ∀ l, ∫ f, Y l f * Y l f ∂ν =
                      ∫ o, (maureyVec x R o i - target i)^2 ∂μ := by
                    intro l
                    simp only [Y]
                    have hmeas : AEStronglyMeasurable (fun o : Option (Fin d × Bool) =>
                        (maureyVec x R o i - target i)^2) μ :=
                      Measurable.aestronglyMeasurable (measurable_of_countable _)
                    have heq := MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ) (i := l) hmeas
                    simp only [μ, ν] at heq ⊢
                    convert heq using 2
                    ext f; ring
                  have hsum_diag : ∑ l₁ : Fin k, ∑ l₂ : Fin k, ∫ f, Y l₁ f * Y l₂ f ∂ν =
                      ∑ l : Fin k, ∫ o, (maureyVec x R o i - target i)^2 ∂μ := by
                    congr 1; ext l₁
                    rw [Finset.sum_eq_single l₁]
                    · exact hdiag l₁
                    · intro l₂ _ hne; exact hcross l₁ l₂ (Ne.symm hne)
                    · intro h; exact (h (Finset.mem_univ l₁)).elim
                  rw [hsum_diag, Finset.sum_const, Finset.card_fin]
                  have halg : ((k : ℝ)⁻¹)^2 * (↑k * ∫ o, (maureyVec x R o i - target i)^2 ∂μ) =
                      (1 / k : ℝ) * ∫ o, (maureyVec x R o i - target i)^2 ∂μ := by
                    field_simp
                  rw [nsmul_eq_mul, halg]
                calc ∑ i : Fin n, ∫ f, (maureyAvg x R k f i - target i)^2 ∂ν
                    ≤ ∑ i : Fin n, (1 / k : ℝ) * ∫ o, (maureyVec x R o i - target i)^2 ∂μ :=
                      Finset.sum_le_sum (fun i _ => hcoord_sum i)
                  _ = (1 / k : ℝ) * ∑ i : Fin n, ∫ o, (maureyVec x R o i - target i)^2 ∂μ := by
                      rw [← Finset.mul_sum]
                  _ ≤ (1 / k : ℝ) * ∑ i : Fin n, ∫ o, (maureyVec x R o i)^2 ∂μ := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      apply Finset.sum_le_sum
                      intro i _
                      have hvar_le : ∫ o, (maureyVec x R o i - target i)^2 ∂μ ≤
                          ∫ o, (maureyVec x R o i)^2 ∂μ := by
                        have hmean_i' := maureyPMF_mean_coord x θ hR hθ i
                        have htarget_i' : target i = (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) := rfl
                        have hE_X : ∫ o, maureyVec x R o i ∂μ = target i := by
                          simp only [μ, htarget_i', hmean_i']
                        have hvar_eq : ∫ o, (maureyVec x R o i - target i)^2 ∂μ =
                            ∫ o, (maureyVec x R o i)^2 ∂μ - (target i)^2 := by
                          calc ∫ o, (maureyVec x R o i - target i)^2 ∂μ
                              = ∫ o, (maureyVec x R o i)^2 - 2 * target i * maureyVec x R o i +
                                  (target i)^2 ∂μ := by congr 1; ext o; ring
                            _ = ∫ o, (maureyVec x R o i)^2 ∂μ -
                                2 * target i * ∫ o, maureyVec x R o i ∂μ +
                                ∫ o, (target i)^2 ∂μ := by
                                rw [MeasureTheory.integral_add Integrable.of_finite Integrable.of_finite]
                                rw [MeasureTheory.integral_sub Integrable.of_finite Integrable.of_finite]
                                rw [MeasureTheory.integral_const_mul]
                            _ = ∫ o, (maureyVec x R o i)^2 ∂μ -
                                2 * target i * target i + (target i)^2 := by
                                rw [hE_X, MeasureTheory.integral_const]
                                simp only [smul_eq_mul, Measure.real]
                                have hprob' : (μ Set.univ).toReal = 1 := by
                                  rw [hμprob.measure_univ, ENNReal.toReal_one]
                                rw [hprob', one_mul]
                            _ = ∫ o, (maureyVec x R o i)^2 ∂μ - (target i)^2 := by ring
                        rw [hvar_eq]
                        have hsq_nonneg : 0 ≤ (target i)^2 := sq_nonneg _
                        linarith
                      exact hvar_le
                  _ = (1 / k : ℝ) * ∫ o, ∑ i : Fin n, (maureyVec x R o i)^2 ∂μ := by
                      congr 1
                      rw [MeasureTheory.integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
                  _ ≤ (1 / k : ℝ) * (R * l1norm θ) := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      have hvar := maureyPMF_variance_bound x θ hR hθ hcol hn
                      simp only [μ]
                      convert hvar using 2
                  _ = R * l1norm θ / k := by ring
              calc E = ∫ f, distSq f ∂ν := hE_eq
                _ = ∫ f, (1 / n : ℝ) * ∑ i : Fin n, (maureyAvg x R k f i - target i)^2 ∂ν := by
                    congr 1; ext f; exact hdistSq_eq f
                _ = (1 / n : ℝ) * ∫ f, ∑ i : Fin n, (maureyAvg x R k f i - target i)^2 ∂ν := by
                    rw [MeasureTheory.integral_const_mul]
                _ = (1 / n : ℝ) * ∑ i : Fin n, ∫ f, (maureyAvg x R k f i - target i)^2 ∂ν := by
                    congr 1
                    rw [MeasureTheory.integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
                _ ≤ (1 / n : ℝ) * (R * l1norm θ / k) := by
                    apply mul_le_mul_of_nonneg_left hsum_var_bound (by positivity)
                _ ≤ 1 * (R * l1norm θ / k) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    rw [one_div]
                    exact inv_le_one_of_one_le₀ hn_ge_1
                _ = R * l1norm θ / k := by ring
            have hPMF_sum : ∑ f : Fin k → Option (Fin d × Bool),
                (productPMFWeight θ R hθ k f).toReal = 1 := by
              have := productPMFWeight_sum_eq_one θ R hθ k
              have hne_top : ∀ f, productPMFWeight θ R hθ k f ≠ ⊤ := by
                intro f
                unfold productPMFWeight
                apply ENNReal.prod_ne_top
                intro l _
                exact PMF.apply_ne_top (maureyPMF θ R hθ) (f l)
              rw [← ENNReal.toReal_sum (fun f _ => hne_top f)]
              rw [this]
              simp
            have hE_lower : E > R * l1norm θ / k := by
              calc E = ∑ f, (productPMFWeight θ R hθ k f).toReal * distSq f := rfl
                _ > ∑ f, (productPMFWeight θ R hθ k f).toReal * (R * l1norm θ / k) := by
                    apply Finset.sum_lt_sum
                    · intro f _
                      by_cases hPf : (productPMFWeight θ R hθ k f).toReal = 0
                      · simp only [hPf, zero_mul, le_refl]
                      · have hPf_pos : 0 < (productPMFWeight θ R hθ k f).toReal := by
                          have hPf_nn : 0 ≤ (productPMFWeight θ R hθ k f).toReal :=
                            ENNReal.toReal_nonneg
                          exact lt_of_le_of_ne hPf_nn (Ne.symm hPf)
                        exact le_of_lt (mul_lt_mul_of_pos_left (h f) hPf_pos)
                    · use f_pos, Finset.mem_univ f_pos
                      exact mul_lt_mul_of_pos_left (h f_pos) hf_pos
                _ = (R * l1norm θ / k) * ∑ f, (productPMFWeight θ R hθ k f).toReal := by
                    rw [← Finset.sum_mul, mul_comm]
                _ = R * l1norm θ / k := by rw [hPMF_sum, mul_one]
            linarith
          obtain ⟨f', hf'⟩ := hbound
          exact le_trans (hf₀_min f') hf'
end LeastSquares
