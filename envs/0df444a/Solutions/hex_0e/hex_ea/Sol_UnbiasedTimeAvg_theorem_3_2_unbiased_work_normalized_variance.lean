-- Prove2me | solution 1 for UnbiasedTimeAvg.theorem_3_2_unbiased_work_normalized_variance
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T18:13:13.749207+00:00
-- url     : https://prove2.me/submissions/05f9b963-1078-4f9b-9e07-c59633d8f456

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_39.hex_73.Def_UnbiasedTimeAvg_timeAvgEstimator
import Definitions.hex_7e.hex_54.Def_UnbiasedTimeAvg_levelEstimator
import Definitions.hex_e0.hex_b8.Def_UnbiasedTimeAvg_singleTermEstimator
import Definitions.hex_19.hex_50.Def_UnbiasedTimeAvg_debiasedEstimator
import Definitions.hex_d1.hex_f2.Def_UnbiasedTimeAvg_levelProb
import Definitions.hex_51.hex_8d.Def_UnbiasedTimeAvg_coinProb
import Definitions.hex_55.hex_2c.Def_UnbiasedTimeAvg_costFhat
import Theorems.hex_86.hex_0d.Thm_UnbiasedTimeAvg_lemma_2_1
import Theorems.hex_e8.hex_42.Thm_UnbiasedTimeAvg_lemma_3_1
import Theorems.hex_8f.hex_69.Thm_UnbiasedTimeAvg_lemma_3_3
import Theorems.hex_25.hex_aa.Thm_UnbiasedTimeAvg_eq_H_3

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma nuBar_pos_goal {ν : ℕ → ℝ} (hν : A1Sequence ν) (j : ℕ) : 0 < nuBar ν j := by
  unfold nuBar
  have hsum : Summable (fun i : ℕ => Real.sqrt (ν (i + j) / (((i + j : ℕ) : ℝ) + 1))) :=
    (summable_nat_add_iff j).mpr hν.summable_sqrt
  exact hsum.tsum_pos (fun i => Real.sqrt_nonneg _) 0
    (Real.sqrt_pos.mpr (div_pos (hν.pos _) (by positivity)))

private lemma nuBar_anti_goal {ν : ℕ → ℝ} (hν : A1Sequence ν) {m n : ℕ} (hmn : m ≤ n) :
    nuBar ν n ≤ nuBar ν m := by
  unfold nuBar
  have hsum : Summable (fun i : ℕ => Real.sqrt (ν (i + m) / (((i + m : ℕ) : ℝ) + 1))) :=
    (summable_nat_add_iff m).mpr hν.summable_sqrt
  have hsplit := hsum.sum_add_tsum_nat_add (n - m)
  have htail : (∑' i : ℕ, Real.sqrt (ν (i + (n - m) + m) / (((i + (n - m) + m : ℕ) : ℝ) + 1))) =
      ∑' i : ℕ, Real.sqrt (ν (i + n) / (((i + n : ℕ) : ℝ) + 1)) := by
    congr 1
    ext i
    have hi : i + (n - m) + m = i + n := by omega
    rw [hi]
  have hfin : 0 ≤ ∑ i ∈ Finset.range (n - m),
      Real.sqrt (ν (i + m) / (((i + m : ℕ) : ℝ) + 1)) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  linarith

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b b' k : ℕ) (hk : 1 ≤ k) (hbb' : b ≤ b') (hb' : 2 * b' ≤ k)
    (μ : ℝ) (hμ : Tendsto (fun h : ℕ => ∫ ω, f (coupledChain g x₀ U h 0 ω) ∂P) atTop (𝓝 μ))
    (N : Ω → ℕ) (hN : Measurable N) (hN_indep : IndepFun N (fun ω i => U i ω) P)
    (hN_law : ∀ l, P {ω | N ω = l} = ENNReal.ofReal (levelProb ν k l))
    (Z' : Ω → ℝ)
    (hZ'_copy : IdentDistrib Z' (singleTermEstimator g x₀ U f b' k (levelProb ν k) N) P P)
    (hZ'_indep : IndepFun (levelEstimator g x₀ U f b' k 0) Z' P)
    (Q : Ω → ℝ) (hQ_meas : Measurable Q) (hQ_bin : ∀ ω, Q ω = 0 ∨ Q ω = 1)
    (hQ_law : P {ω | Q ω = 1} = ENNReal.ofReal (coinProb ν b'))
    (hQ_indep : IndepFun Q (fun ω => (levelEstimator g x₀ U f b' k 0 ω, Z' ω)) P) :
    MemLp (debiasedEstimator g x₀ U f b' k (coinProb ν b') Q Z') 2 P ∧
    ∫ ω, debiasedEstimator g x₀ U f b' k (coinProb ν b') Q Z' ω ∂P = μ ∧
    Summable (fun l : ℕ => levelProb ν k l * (3 * (k : ℝ) * 2 ^ l)) ∧
    costFhat (levelProb ν k) (coinProb ν b') k ≤ k + 9 * coinProb ν b' * k ∧
    costFhat (levelProb ν k) (coinProb ν b') k *
        variance (debiasedEstimator g x₀ U f b' k (coinProb ν b') Q Z') P
      ≤ k * variance (timeAvgEstimator g x₀ U f b k) P
        + 8610 * (nuBar ν 0) ^ 2 * max (coinProb ν b') (Real.sqrt (((b' : ℝ) - b) / k)) := by
  set p := levelProb ν k with hp_def
  set q := coinProb ν b' with hq_def
  set f₀ := levelEstimator g x₀ U f b' k 0 with hf₀_def
  set Z := singleTermEstimator g x₀ U f b' k p N with hZ_def
  set fhat := debiasedEstimator g x₀ U f b' k q Q Z' with hfhat_def
  have hnu0_pos : 0 < nuBar ν 0 := nuBar_pos_goal hA1.seq 0
  have hnub_pos : 0 < nuBar ν (b' / 2) := nuBar_pos_goal hA1.seq (b' / 2)
  have hq_pos : 0 < q := div_pos hnub_pos hnu0_pos
  have hq_le_one : q ≤ 1 := by
    rw [hq_def, coinProb, div_le_one hnu0_pos]
    exact nuBar_anti_goal hA1.seq (Nat.zero_le _)
  obtain ⟨hZ_memLp, hZ_unbiased, hcost_sum, hcostZ_le, hZ_sq⟩ :=
    lemma_3_3 hM hA1 b' k hk hb' N hN hN_indep hN_law μ hμ
  have hZ'_memLp : MemLp Z' 2 P := (hZ'_copy.memLp_iff (p := 2)).mpr hZ_memLp
  have hZ'_int : ∫ ω, Z' ω ∂P = ∫ ω, Z ω ∂P := hZ'_copy.integral_eq
  have hZ'_sq : ∫ ω, Z' ω ^ 2 ∂P = ∫ ω, Z ω ^ 2 ∂P :=
    (hZ'_copy.comp (measurable_id.pow_const 2)).integral_eq
  have hf₀_memLp : MemLp f₀ 2 P := by
    rw [hf₀_def]
    unfold levelEstimator
    have hzero : ((k * (2 ^ 0 - 1) : ℕ) : ℤ) = 0 := by simp
    simp only [hzero]
    exact (memLp_finsetSum (Finset.Ico b' k) (fun i _ => hM.memLp_f i)).const_mul _
  obtain ⟨hfhat_memLp, _, hvar_fhat⟩ :=
    eq_H_3 f₀ Z' Q q hq_pos hf₀_memLp hZ'_memLp hZ'_indep hQ_meas hQ_bin hQ_law hQ_indep
  -- Unbiasedness: E[fhat] = μ
  have hQ_int : ∫ ω, Q ω ∂P = q := by
    have hQ_ind : Q = Set.indicator {ω | Q ω = 1} (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases h1 : Q ω = 1
      · simp [Set.indicator_of_mem, h1]
      · have h0 : Q ω = 0 := (hQ_bin ω).resolve_right h1
        simp [Set.indicator_of_notMem, h0]
    have hmeas_set : MeasurableSet {ω | Q ω = 1} := hQ_meas (measurableSet_singleton 1)
    rw [hQ_ind, integral_indicator_const _ hmeas_set,
      smul_eq_mul, mul_one, Measure.real, hQ_law, ENNReal.toReal_ofReal hq_pos.le]
  have hQ_indep_Z' : IndepFun Q Z' P := hQ_indep.comp measurable_id measurable_snd
  have hQZ'_int : ∫ ω, Q ω * Z' ω ∂P = q * ∫ ω, Z ω ∂P := by
    have h := hQ_indep_Z'.integral_fun_mul_eq_mul_integral
      hQ_meas.aestronglyMeasurable hZ'_memLp.aestronglyMeasurable
    rw [h, hQ_int, hZ'_int]
  have hfhat_unbiased : ∫ ω, fhat ω ∂P = μ := by
    have hterm_int : Integrable (fun ω => q⁻¹ * Q ω * Z' ω) P := by
      have hsub := (hfhat_memLp.sub hf₀_memLp).integrable one_le_two
      exact hsub.congr (Filter.Eventually.of_forall (fun ω => by simp only [Pi.sub_apply]; ring))
    have hfhat_eq : fhat = fun ω => f₀ ω + q⁻¹ * Q ω * Z' ω := rfl
    rw [hfhat_eq, integral_add (hf₀_memLp.integrable one_le_two) hterm_int]
    have hmul : ∫ ω, q⁻¹ * Q ω * Z' ω ∂P = ∫ ω, Z ω ∂P := by
      have : (fun ω => q⁻¹ * Q ω * Z' ω) = fun ω => q⁻¹ * (Q ω * Z' ω) := by ext ω; ring
      rw [this, integral_const_mul, hQZ'_int, inv_mul_cancel_left₀ hq_pos.ne']
    rw [hmul, ← integral_add (hf₀_memLp.integrable one_le_two) (hZ_memLp.integrable one_le_two)]
    exact hZ_unbiased
  -- Cost bound
  have hcostFhat_le : costFhat p q k ≤ (k : ℝ) + 9 * q * (k : ℝ) := by
    unfold costFhat
    have hmul : q * costZ p k ≤ q * (9 * (k : ℝ)) := mul_le_mul_of_nonneg_left hcostZ_le hq_pos.le
    linarith
  -- Work-normalized variance bound
  set β : ℝ := max q (Real.sqrt (((b' : ℝ) - (b : ℝ)) / (k : ℝ))) with hβ_def
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq_le_β : q ≤ β := le_max_left _ _
  have hsqrt_le_β : Real.sqrt (((b' : ℝ) - (b : ℝ)) / (k : ℝ)) ≤ β := le_max_right _ _
  have hβ_nonneg : 0 ≤ β := le_trans hq_pos.le hq_le_β
  have hβ_le_one : β ≤ 1 := by
    apply max_le hq_le_one
    rw [Real.sqrt_le_one]
    rw [div_le_one hk_pos]
    have : (2 : ℝ) * (b' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb'
    have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  -- Bound variance f₀ from lemma_3_1
  have hvar_f₀ : variance f₀ P ≤
      variance (timeAvgEstimator g x₀ U f b k) P + 796 * (nuBar ν 0) ^ 2 * β / (k : ℝ) := by
    have h31 := lemma_3_1 hM hA1 b b' k hk hbb' hb'
    have hpow32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have : (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by
        rw [Real.rpow_add hk_pos, Real.rpow_one]
      rw [this]
      norm_num
    have hrew : 796 * (nuBar ν 0) ^ 2 / (k : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ((b' : ℝ) - (b : ℝ)) =
        796 * (nuBar ν 0) ^ 2 * Real.sqrt (((b' : ℝ) - (b : ℝ)) / (k : ℝ)) / (k : ℝ) := by
      rw [hpow32, Real.sqrt_div (sub_nonneg.mpr (Nat.cast_le.mpr hbb'))]
      ring
    rw [hrew] at h31
    have h1 : 796 * (nuBar ν 0) ^ 2 * Real.sqrt (((b' : ℝ) - (b : ℝ)) / (k : ℝ)) / (k : ℝ) ≤
        796 * (nuBar ν 0) ^ 2 * β / (k : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le_β (by positivity)) hk_pos.le
    linarith
  -- Bound q⁻¹ * E[Z'²]
  have hZ'_term : q⁻¹ * ∫ ω, Z' ω ^ 2 ∂P ≤ 20 * (nuBar ν 0) ^ 2 * β / (k : ℝ) := by
    rw [hZ'_sq]
    have hZ_div : ∫ ω, Z ω ^ 2 ∂P ≤ 20 * (nuBar ν (b' / 2)) ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have hnu_eq : nuBar ν (b' / 2) = q * nuBar ν 0 := by
      rw [hq_def, coinProb, div_mul_cancel₀ _ hnu0_pos.ne']
    calc q⁻¹ * ∫ ω, Z ω ^ 2 ∂P
        ≤ q⁻¹ * (20 * (nuBar ν (b' / 2)) ^ 2 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ_div (inv_nonneg.mpr hq_pos.le)
      _ = 20 * (nuBar ν 0) ^ 2 * q / (k : ℝ) := by
          rw [hnu_eq]; field_simp [hq_pos.ne']
      _ ≤ 20 * (nuBar ν 0) ^ 2 * β / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_β (by positivity)) hk_pos.le
  -- Combined variance bound
  have hvar_comb : variance fhat P ≤
      variance (timeAvgEstimator g x₀ U f b k) P + 816 * (nuBar ν 0) ^ 2 * β / (k : ℝ) := by
    calc variance fhat P
        ≤ variance f₀ P + q⁻¹ * ∫ ω, Z' ω ^ 2 ∂P := hvar_fhat
      _ ≤ (variance (timeAvgEstimator g x₀ U f b k) P + 796 * (nuBar ν 0) ^ 2 * β / (k : ℝ)) +
          20 * (nuBar ν 0) ^ 2 * β / (k : ℝ) := add_le_add hvar_f₀ hZ'_term
      _ = variance (timeAvgEstimator g x₀ U f b k) P + 816 * (nuBar ν 0) ^ 2 * β / (k : ℝ) := by
          ring
  -- Bound k * Var(f_k) ≤ 50 * nuBar(0)^2 from lemma_2_1
  have hk_var_fk : (k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P ≤ 50 * (nuBar ν 0) ^ 2 := by
    have hkb_pos : 0 < k - b := by omega
    have h21 := lemma_2_1 hM hA1 b (k - b) hkb_pos
    have hfk_eq : (fun ω => (1 / ((k - b : ℕ) : ℝ)) *
        ∑ i ∈ Finset.Ico b (b + (k - b)), f (coupledChain g x₀ U i 0 ω)) =
        timeAvgEstimator g x₀ U f b k := by
      ext ω
      unfold timeAvgEstimator
      rw [Nat.add_sub_of_le (by omega : b ≤ k), Nat.cast_sub (by omega : b ≤ k)]
    rw [hfk_eq] at h21
    have hsq : variance (timeAvgEstimator g x₀ U f b k) P ≤
        (5 * nuBar ν 0 / Real.sqrt ((k - b : ℕ) : ℝ)) ^ 2 := by
      have hvar_nn : 0 ≤ variance (timeAvgEstimator g x₀ U f b k) P := variance_nonneg _ _
      calc variance (timeAvgEstimator g x₀ U f b k) P
          = (Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P)) ^ 2 :=
            (Real.sq_sqrt hvar_nn).symm
        _ ≤ (5 * nuBar ν 0 / Real.sqrt ((k - b : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) h21 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hkb_real_pos : (0 : ℝ) < ((k - b : ℕ) : ℝ) := by exact_mod_cast hkb_pos
    have hkb_half : (k : ℝ) ≤ 2 * ((k - b : ℕ) : ℝ) := by
      have : k ≤ 2 * (k - b) := by omega
      exact_mod_cast this
    have hmul : (k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P ≤
        (k : ℝ) * ((5 * nuBar ν 0) ^ 2 / ((k - b : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq hk_pos.le
    have h2 : (k : ℝ) * ((5 * nuBar ν 0) ^ 2 / ((k - b : ℕ) : ℝ)) ≤ 2 * (5 * nuBar ν 0) ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hkb_real_pos]
      have hsq_nn : 0 ≤ (5 * nuBar ν 0) ^ 2 := sq_nonneg _
      nlinarith only [hkb_half, hsq_nn]
    linarith only [hmul, h2]
  -- Final work-normalized variance calculation
  have hcostFhat_le_β : costFhat p q k ≤ (k : ℝ) * (1 + 9 * β) := by
    have hqβ : 9 * q * (k : ℝ) ≤ 9 * β * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_β (by norm_num)) hk_pos.le
    linarith only [hcostFhat_le, hqβ]
  have hfinal : costFhat p q k * variance fhat P ≤
      (k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P +
        8610 * (nuBar ν 0) ^ 2 * β := by
    have hvar_nn : 0 ≤ variance fhat P := variance_nonneg _ _
    have h1 : costFhat p q k * variance fhat P ≤
        ((k : ℝ) * (1 + 9 * β)) *
          (variance (timeAvgEstimator g x₀ U f b k) P + 816 * (nuBar ν 0) ^ 2 * β / (k : ℝ)) := by
      calc costFhat p q k * variance fhat P
          ≤ ((k : ℝ) * (1 + 9 * β)) * variance fhat P :=
            mul_le_mul_of_nonneg_right hcostFhat_le_β hvar_nn
        _ ≤ ((k : ℝ) * (1 + 9 * β)) *
              (variance (timeAvgEstimator g x₀ U f b k) P + 816 * (nuBar ν 0) ^ 2 * β / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar_comb (by positivity)
    have hexpand : ((k : ℝ) * (1 + 9 * β)) *
        (variance (timeAvgEstimator g x₀ U f b k) P + 816 * (nuBar ν 0) ^ 2 * β / (k : ℝ)) =
        (k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P +
        9 * ((k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P) * β +
        816 * (nuBar ν 0) ^ 2 * β +
        7344 * (nuBar ν 0) ^ 2 * β ^ 2 := by
      field_simp [hk_pos.ne']
      ring
    rw [hexpand] at h1
    have hβ2 : β ^ 2 ≤ β := by nlinarith only [hβ_nonneg, hβ_le_one]
    have hterm1 : 9 * ((k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P) * β ≤
        450 * (nuBar ν 0) ^ 2 * β := by
      have h9 : 9 * ((k : ℝ) * variance (timeAvgEstimator g x₀ U f b k) P) ≤ 450 * (nuBar ν 0) ^ 2 := by
        linarith only [hk_var_fk]
      exact mul_le_mul_of_nonneg_right h9 hβ_nonneg
    have hterm2 : 7344 * (nuBar ν 0) ^ 2 * β ^ 2 ≤ 7344 * (nuBar ν 0) ^ 2 * β := by
      have hc_nn : 0 ≤ 7344 * (nuBar ν 0) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hβ2 hc_nn
    linarith only [h1, hterm1, hterm2]
  exact ⟨hfhat_memLp, hfhat_unbiased, hcost_sum, hcostFhat_le, hfinal⟩
