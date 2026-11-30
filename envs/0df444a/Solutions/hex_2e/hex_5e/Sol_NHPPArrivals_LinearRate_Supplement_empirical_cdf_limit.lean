-- Prove2me | solution 1 for NHPPArrivals.LinearRate.Supplement.empirical_cdf_limit
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:33.259608+00:00
-- url     : https://prove2.me/submissions/63c46459-1bf3-4543-a56c-3efa9a740e66

import Mathlib
import Definitions.hex_e1.hex_5d.Def_NHPPArrivals_LinearRate_Supplement_EmpiricalCdf

open NHPPArrivals
open NHPPArrivals.LinearRate
open NHPPArrivals.LinearRate.Supplement

open MeasureTheory Filter Topology

theorem solution {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (lam : ℝ → ℝ) (T c : ℝ) (hrate : AdmissibleRate lam T) (hc : 0 < c)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hN : IsNHPP P (fun s => c * lam s) T N X)
    (Y : (n : ℕ) → Ξ → Fin n → ℝ) (hY : ConditionalRows P N X T Q Y) :
    ∀ᵐ ξ ∂Q, Tendsto
      (fun n : ℕ => uniformError (empiricalCdf (Y n ξ)) (condCdf lam T))
      atTop (𝓝 0) := by
        classical
        have chern : ∀ (n : ℕ) (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 0 < n),
            ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => ε ≤ |(k:ℝ)/n - p|),
              (n.choose k : ℝ) * p^k * (1-p)^(n-k) ≤ 2 * Real.exp (-(n * (ε^2/4))) := by
          intro n p ε hp0 hp1 hε hε1 hn
          have hnr : (0:ℝ) < n := by exact_mod_cast hn
          have mgf : ∀ μ : ℝ, |μ| ≤ 1 → ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (μ * k)
              ≤ Real.exp (n * (p * (μ + μ^2))) := by
            intro μ hμ
            have h1 : ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (μ * k)
                = (p * Real.exp μ + (1 - p))^n := by
              rw [add_pow]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
            rw [h1]
            have h2 : Real.exp μ - 1 - μ ≤ μ^2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hμ)).2
            have h3 : p * Real.exp μ + (1 - p) ≤ Real.exp (p * (μ + μ^2)) := by
              have := Real.add_one_le_exp (p * (μ + μ^2))
              nlinarith
            have h4 : 0 ≤ p * Real.exp μ + (1 - p) := by positivity
            calc (p * Real.exp μ + (1 - p))^n ≤ (Real.exp (p * (μ + μ^2)))^n := pow_le_pow_left₀ h4 h3 n
              _ = _ := by rw [← Real.exp_nat_mul]
          set lam := ε / 2 with hlam
          have hl0 : 0 < lam := by positivity
          have hl1 : |lam| ≤ 1 := by rw [abs_of_pos hl0]; linarith
          have hl1' : |-lam| ≤ 1 := by rw [abs_neg]; exact hl1
          have key : ∀ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => ε ≤ |(k:ℝ)/n - p|),
              (n.choose k : ℝ) * p^k * (1-p)^(n-k) ≤
                (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (lam * k) * Real.exp (-(lam * n * (p + ε)))
                + (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (-lam * k) * Real.exp (lam * n * (p - ε)) := by
            intro k hk
            simp only [Finset.mem_filter] at hk
            have hw : 0 ≤ (n.choose k : ℝ) * p^k * (1-p)^(n-k) := by
              have : 0 ≤ 1 - p := by linarith
              positivity
            have hk2 : n * ε ≤ |(k:ℝ) - n * p| := by
              have : (k:ℝ)/n - p = ((k:ℝ) - n * p) / n := by field_simp
              rw [this, abs_div, abs_of_pos hnr, le_div_iff₀ hnr] at hk
              linarith [hk.2]
            rcases le_abs'.1 hk2 with h | h
            · have : 1 ≤ Real.exp (-lam * k) * Real.exp (lam * n * (p - ε)) := by
                rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
              have h5 : 0 ≤ (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (lam * k) * Real.exp (-(lam * n * (p + ε))) := by positivity
              nlinarith
            · have : 1 ≤ Real.exp (lam * k) * Real.exp (-(lam * n * (p + ε))) := by
                rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
              have h5 : 0 ≤ (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (-lam * k) * Real.exp (lam * n * (p - ε)) := by positivity
              nlinarith
          calc _ ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => ε ≤ |(k:ℝ)/n - p|),
                ((n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (lam * k) * Real.exp (-(lam * n * (p + ε)))
                + (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (-lam * k) * Real.exp (lam * n * (p - ε))) :=
                  Finset.sum_le_sum key
            _ ≤ ∑ k ∈ Finset.range (n+1),
                ((n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (lam * k) * Real.exp (-(lam * n * (p + ε)))
                + (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (-lam * k) * Real.exp (lam * n * (p - ε))) := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  intro k _ _
                  have : 0 ≤ 1 - p := by linarith
                  positivity
            _ = (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (lam * k)) * Real.exp (-(lam * n * (p + ε)))
                + (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * Real.exp (-lam * k)) * Real.exp (lam * n * (p - ε)) := by
                  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
            _ ≤ Real.exp (n * (p * (lam + lam^2))) * Real.exp (-(lam * n * (p + ε)))
                + Real.exp (n * (p * (-lam + (-lam)^2))) * Real.exp (lam * n * (p - ε)) := by
                  gcongr
                  · exact mgf lam hl1
                  · exact mgf (-lam) hl1'
            _ ≤ 2 * Real.exp (-(n * (ε^2/4))) := by
                  rw [← Real.exp_add, ← Real.exp_add, two_mul]
                  gcongr
                  · rw [hlam]; nlinarith [mul_nonneg (mul_nonneg hnr.le (sub_nonneg.2 hp1)) (sq_nonneg (ε/2))]
                  · rw [hlam]; nlinarith [mul_nonneg (mul_nonneg hnr.le (sub_nonneg.2 hp1)) (sq_nonneg (ε/2))]
        obtain ⟨hT, hint, hnn, hfin⟩ := hrate
        have hFcont : ContinuousOn (condCdf lam T) (Set.Icc 0 1) := by
          have h1 := intervalIntegral.continuousOn_primitive_interval' (a := 0) hint Set.left_mem_uIcc
          rw [Set.uIcc_of_le hT.le] at h1
          have h2 : ContinuousOn (fun t : ℝ => cumRate lam (t * T)) (Set.Icc 0 1) := by
            refine h1.comp (continuous_id.mul continuous_const).continuousOn ?_
            intro t ht; exact ⟨mul_nonneg ht.1 hT.le, by nlinarith [ht.2]⟩
          exact h2.div_const _
        have tail : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 0 < n →
            Q {ξ | ε ≤ |empiricalCdf (Y n ξ) t - condCdf lam T t|} ≤
              ENNReal.ofReal (2 * Real.exp (-(n * (ε^2/4)))) := by
          intro t ht ε hε hε1 n hn
          obtain ⟨hYm, hYl⟩ := hY n
          obtain ⟨⟨hNmeas, hXmeas, hpath⟩, hinc⟩ := hN
          have hr0 : 0 ≤ t * T := mul_nonneg ht.1 hT.le
          have hrT : t * T ≤ T := by nlinarith [ht.2]
          have hi1 : IntervalIntegrable lam volume 0 (t*T) := hint.mono_set (by
            rw [Set.uIcc_of_le hr0, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl hrT)
          have hi2 : IntervalIntegrable lam volume (t*T) T := hint.mono_set (by
            rw [Set.uIcc_of_le hrT, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hr0 le_rfl)
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have q1 : 0 ≤ ∫ s in (0:ℝ)..(t*T), lam s :=
            intervalIntegral.integral_nonneg hr0 (fun u hu => hnn u ⟨hu.1, hu.2.trans hrT⟩)
          have q2 : 0 ≤ ∫ s in (t*T)..T, lam s :=
            intervalIntegral.integral_nonneg hrT (fun u hu => hnn u ⟨hr0.trans hu.1, hu.2⟩)
          have hΛpos : 0 < cumRate lam T := by
            unfold cumRate
            rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_ hint]
            · refine ⟨hT, ?_⟩
              have hsub : Set.Ioc 0 T \ {s ∈ Set.Icc (0:ℝ) T | lam s = 0} ⊆ Function.support lam ∩ Set.Ioc 0 T := by
                intro s hs; exact ⟨fun h => hs.2 ⟨Set.Ioc_subset_Icc_self hs.1, h⟩, hs.1⟩
              refine lt_of_lt_of_le ?_ (measure_mono hsub)
              rw [measure_diff_null (hfin.measure_zero _), Real.volume_Ioc]; simpa using hT
            · rw [Set.uIoc_of_le hT.le]
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact hnn s (Set.Ioc_subset_Icc_self hs)
          have hp0 : 0 ≤ condCdf lam T t := div_nonneg q1 hΛpos.le
          have hp1 : condCdf lam T t ≤ 1 := by
            unfold condCdf; rw [div_le_one hΛpos]; unfold cumRate; linarith
          have hEm : Measurable (fun y : Fin n → ℝ => empiricalCdf y t) := by
            have : (fun y : Fin n → ℝ => empiricalCdf y t) = fun y => (∑ i, if y i ≤ t then (1:ℝ) else 0) / n := by
              funext y; unfold empiricalCdf; rw [Finset.sum_boole]
            rw [this]
            refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
            exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const measurable_const
          have hSm : MeasurableSet {y : Fin n → ℝ | ε ≤ |empiricalCdf y t - condCdf lam T t|} :=
            measurableSet_le measurable_const ((hEm.sub_const _).abs)
          have hZm : Measurable (fun ω (i : Fin n) => X (i:ℕ) ω / T) :=
            measurable_pi_lambda _ fun i => (hXmeas i).div_const T
          have hQ : Q {ξ | ε ≤ |empiricalCdf (Y n ξ) t - condCdf lam T t|} = (P {ω | N T ω = n})⁻¹ *
              P ((fun ω (i : Fin n) => X (i:ℕ) ω / T) ⁻¹' {y : Fin n → ℝ | ε ≤ |empiricalCdf y t - condCdf lam T t|}
                ∩ {ω | N T ω = n}) := by
            have : {ξ | ε ≤ |empiricalCdf (Y n ξ) t - condCdf lam T t|} =
                Y n ⁻¹' {y : Fin n → ℝ | ε ≤ |empiricalCdf y t - condCdf lam T t|} := rfl
            rw [this, ← Measure.map_apply hYm hSm, hYl, conditionalVectorLaw, Measure.map_apply hZm hSm,
              Measure.smul_apply, Measure.restrict_apply (hZm hSm), smul_eq_mul]
          have hN0m := hNmeas 0 ⟨le_rfl, hT.le⟩
          have hNrm := hNmeas (t*T) ⟨hr0, hrT⟩
          have hNTm := hNmeas T ⟨hT.le, le_rfl⟩
          set A : ℕ → Set Ω := fun k => {ω | N (t*T) ω - N 0 ω = k ∧ N T ω - N (t*T) ω = n - k} with hA
          have hAm : ∀ k, MeasurableSet (A k) := fun k =>
            ((hNrm.sub hN0m) (measurableSet_singleton k)).inter ((hNTm.sub hNrm) (measurableSet_singleton (n-k)))
          have hAdisj : ∀ (s : Finset ℕ), (↑s : Set ℕ).PairwiseDisjoint A := by
            intro s i _ j _ hij
            rw [Function.onFun, Set.disjoint_left]
            rintro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hij (h1.symm.trans h2)
          have hPA : ∀ k, P (A k) = ProbabilityTheory.poissonMeasure (Real.toNNReal (∫ s in (0:ℝ)..(t*T), c * lam s)) {k}
              * ProbabilityTheory.poissonMeasure (Real.toNNReal (∫ s in (t*T)..T, c * lam s)) {n - k} := by
            intro k
            have h := hinc 2 ![0, t*T] ![t*T, T] ![k, n - k] (by
              intro i; fin_cases i <;> simp [hr0, hrT]) (by
              intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
            rw [Fin.prod_univ_two] at h
            have hset : A k = {ω | ∀ i : Fin 2, N (![t*T, T] i) ω - N (![0, t*T] i) ω = ![k, n-k] i} := by
              ext ω; simp [hA, Fin.forall_fin_two]
            rw [hset, h]; simp
          have hG : ∀ᵐ ω ∂P, N 0 ω = 0 ∧ N (t*T) ω ≤ N T ω ∧
              (N T ω = n → empiricalCdf (fun i : Fin n => X (i:ℕ) ω / T) t = (N (t*T) ω : ℝ) / n) := by
            filter_upwards [hpath] with ω ⟨_, hpos, hcnt⟩
            have c0 := hcnt 0 ⟨le_rfl, hT.le⟩
            have cr := hcnt (t*T) ⟨hr0, hrT⟩
            refine ⟨?_, ?_, ?_⟩
            · rw [c0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j hj; exact not_le.2 (hpos j (Finset.mem_range.1 hj)).1
            · rw [cr]; exact (Finset.card_filter_le _ _).trans (by simp)
            · intro hNT
              rw [cr, hNT]; unfold empiricalCdf; congr 1
              simp only [div_le_iff₀ hT]
              rw [Finset.card_filter, Finset.card_filter]
              exact_mod_cast Fin.sum_univ_eq_sum_range (fun j => if X j ω ≤ t * T then 1 else 0) n
          have hE : P ((fun ω (i : Fin n) => X (i:ℕ) ω / T) ⁻¹' {y : Fin n → ℝ | ε ≤ |empiricalCdf y t - condCdf lam T t|}
                ∩ {ω | N T ω = n}) = ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => ε ≤ |(k:ℝ)/n - condCdf lam T t|), P (A k) := by
            rw [← measure_biUnion_finset (hAdisj _) (fun k _ => hAm k)]
            apply measure_congr
            rw [Filter.eventuallyEq_set]
            filter_upwards [hG] with ω ⟨h0, hle, hemp⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iUnion, hA,
              Finset.mem_filter, Finset.mem_range, exists_prop, h0]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨N (t*T) ω, ⟨by omega, ?_⟩, by omega, by omega⟩
              rw [hemp h2] at h1; exact h1
            · rintro ⟨k, ⟨hk, hkε⟩, h1, h2⟩
              have hNT : N T ω = n := by omega
              refine ⟨?_, hNT⟩
              rw [hemp hNT]; have : N (t*T) ω = k := by omega
              rw [this]; exact hkε
          have hTot : P {ω | N T ω = n} = ∑ k ∈ Finset.range (n+1), P (A k) := by
            rw [← measure_biUnion_finset (hAdisj _) (fun k _ => hAm k)]
            apply measure_congr
            rw [Filter.eventuallyEq_set]
            filter_upwards [hG] with ω ⟨h0, hle, hemp⟩
            simp only [Set.mem_setOf_eq, Set.mem_iUnion, hA, Finset.mem_range, exists_prop, h0]
            constructor
            · intro h2
              exact ⟨N (t*T) ω, by omega, by omega, by omega⟩
            · rintro ⟨k, hk, h1, h2⟩
              omega
          have hΛne : cumRate lam T ≠ 0 := hΛpos.ne'
          obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c * cumRate lam (t*T) := ⟨_, rfl⟩
          obtain ⟨b, hb⟩ : ∃ b : ℝ, b = c * (cumRate lam T - cumRate lam (t*T)) := ⟨_, rfl⟩
          have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hc.le q1
          have hb0 : 0 ≤ b := by rw [hb]; unfold cumRate; exact mul_nonneg hc.le (by linarith)
          have ha' : ((Real.toNNReal (∫ s in (0:ℝ)..(t*T), c * lam s)) : ℝ) = a := by
            rw [intervalIntegral.integral_const_mul, Real.coe_toNNReal _ (mul_nonneg hc.le q1), ha]; rfl
          have hb' : ((Real.toNNReal (∫ s in (t*T)..T, c * lam s)) : ℝ) = b := by
            rw [intervalIntegral.integral_const_mul, Real.coe_toNNReal _ (mul_nonneg hc.le q2), hb]
            unfold cumRate; congr 1; linarith
          have hpois : ∀ (s : NNReal) (k : ℕ), ProbabilityTheory.poissonMeasure s {k} =
              ENNReal.ofReal (Real.exp (-s) * s^k / k.factorial) := by
            intro s k
            rw [← ProbabilityTheory.poissonMeasure_real_singleton, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
          have hae : a = (c * cumRate lam T) * condCdf lam T t := by
            rw [ha]; unfold condCdf; field_simp
          have hbe : b = (c * cumRate lam T) * (1 - condCdf lam T t) := by
            rw [hb]; unfold condCdf; field_simp
          obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (-a) * Real.exp (-b) * (c * cumRate lam T)^n / n.factorial := ⟨_, rfl⟩
          have hKpos : 0 < K := by
            rw [hK]
            exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (pow_pos (mul_pos hc hΛpos) _))
              (Nat.cast_pos.2 (Nat.factorial_pos _))
          have hw : ∀ k ∈ Finset.range (n+1), P (A k) = ENNReal.ofReal (K * ((n.choose k : ℝ) *
              (condCdf lam T t)^k * (1 - condCdf lam T t)^(n-k))) := by
            intro k hk
            have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            rw [hPA, hpois, hpois, ha', hb', ← ENNReal.ofReal_mul
              (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ha0 _)) (Nat.cast_nonneg _))]
            congr 1
            have hfac : (n.factorial : ℝ) = n.choose k * k.factorial * (n-k).factorial := by
              exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk').symm
            have hs : (c * cumRate lam T)^n = (c * cumRate lam T)^k * (c * cumRate lam T)^(n-k) := by
              rw [← pow_add, Nat.add_sub_cancel' hk']
            rw [hK, hfac, hs]
            nth_rewrite 2 [hae]
            nth_rewrite 2 [hbe]
            have hch : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
            rw [mul_pow (c * cumRate lam T) (condCdf lam T t), mul_pow (c * cumRate lam T) (1 - condCdf lam T t)]
            field_simp
          have hsumall : ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (condCdf lam T t)^k *
              (1 - condCdf lam T t)^(n-k) = 1 := by
            have := add_pow (condCdf lam T t) (1 - condCdf lam T t) n
            rw [show condCdf lam T t + (1 - condCdf lam T t) = 1 by ring, one_pow] at this
            exact (Finset.sum_congr rfl fun k _ => by ring).trans this.symm
          have hnonneg : ∀ k, 0 ≤ K * ((n.choose k : ℝ) * (condCdf lam T t)^k * (1 - condCdf lam T t)^(n-k)) :=
            fun k => by
              have : 0 ≤ 1 - condCdf lam T t := by linarith
              positivity
          rw [hQ, hE, hTot, Finset.sum_congr rfl hw,
            Finset.sum_congr rfl (fun k hk => hw k (Finset.mem_filter.1 hk).1),
            ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnonneg k), ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnonneg k),
            ← Finset.mul_sum, ← Finset.mul_sum, hsumall, mul_one, ENNReal.ofReal_mul hKpos.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hKpos).ne' ENNReal.ofReal_ne_top, one_mul]
          exact ENNReal.ofReal_le_ofReal (chern n _ ε hp0 hp1 hε hε1 hn)
        have bc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            ∀ᵐ ξ ∂Q, ∀ᶠ n in atTop, |empiricalCdf (Y n ξ) t - condCdf lam T t| < ε := by
          intro t ht ε hε hε1
          have hs := ae_eventually_notMem (μ := Q)
            (s := fun n => {ξ | ε ≤ |empiricalCdf (Y n ξ) t - condCdf lam T t|}) ?_
          · filter_upwards [hs] with ξ hξ
            filter_upwards [hξ] with n hn
            simpa using hn
          · have hr : 0 < ε^2/4 := by positivity
            have hsum : Summable (fun n : ℕ => 2 * Real.exp (-(n * (ε^2/4)))) := by
              have : Summable (fun n : ℕ => (Real.exp (-(ε^2/4)))^n) :=
                summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
              refine (this.mul_left 2).congr fun n => ?_
              rw [← Real.exp_nat_mul]; ring_nf
            refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-((n:ℕ) * (ε^2/4))))) ?_ ?_
            · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]; exact ENNReal.ofReal_ne_top
            · refine ENNReal.tsum_le_tsum fun n => ?_
              rcases Nat.eq_zero_or_pos n with h0 | hpos
              · subst h0
                refine (prob_le_one).trans ?_
                simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
                rw [ENNReal.one_le_ofReal]; norm_num
              · exact tail t ht ε hε hε1 n hpos
        have hall : ∀ᵐ ξ ∂Q, ∀ M j m : ℕ, j ≤ M → 0 < M →
            ∀ᶠ n in atTop, |empiricalCdf (Y n ξ) (j/M) - condCdf lam T (j/M)| < 1/((m:ℝ)+1) := by
          rw [ae_all_iff]; intro M; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro m
          by_cases hjM : j ≤ M ∧ 0 < M
          · have hm : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
            have hm1 : 1/((m:ℝ)+1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
            have hjt : (j:ℝ)/M ∈ Set.Icc (0:ℝ) 1 := by
              have hM : (0:ℝ) < M := by exact_mod_cast hjM.2
              refine ⟨by positivity, ?_⟩
              rw [div_le_one hM]; exact_mod_cast hjM.1
            filter_upwards [bc _ hjt _ hm hm1] with ξ hξ
            intro _ _; exact hξ
          · exact Filter.Eventually.of_forall fun ξ h1 h2 => absurd ⟨h1, h2⟩ hjM
        have hmono : ∀ (n : ℕ) (x : Fin n → ℝ) (s u : ℝ), s ≤ u → empiricalCdf x s ≤ empiricalCdf x u := by
          intro n x s u hsu
          unfold empiricalCdf
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_le_card (by intro i hi; simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans hsu⟩)
        have hUC := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hFcont
        rw [Metric.uniformContinuousOn_iff] at hUC
        filter_upwards [hall] with ξ hξ
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδF⟩ := hUC (ε/4) (by positivity)
        obtain ⟨M, hM⟩ := exists_nat_gt (1/δ)
        have hM0 : 0 < M := by
          have : (0:ℝ) < M := lt_trans (by positivity) hM
          exact_mod_cast this
        have hMr : (0:ℝ) < M := by exact_mod_cast hM0
        have hMδ : 1/(M:ℝ) < δ := by
          rw [div_lt_iff₀ hMr]; rw [div_lt_iff₀ hδ] at hM; linarith
        obtain ⟨m, hm⟩ := exists_nat_gt (4/ε)
        have hmε : 1/((m:ℝ)+1) < ε/4 := by
          rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hm; nlinarith
        have hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (M+1),
            |empiricalCdf (Y n ξ) (j/M) - condCdf lam T (j/M)| < 1/((m:ℝ)+1) := by
          rw [Filter.eventually_all_finset]
          intro j hj
          exact hξ M j m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hM0
        filter_upwards [hev] with n hn
        have hb : uniformError (empiricalCdf (Y n ξ)) (condCdf lam T) ≤ ε/2 := by
          unfold uniformError
          apply Real.sSup_le _ (by positivity)
          rintro _ ⟨t, ht, rfl⟩
          have htM0 : 0 ≤ t * M := mul_nonneg ht.1 hMr.le
          have hj₁ : ((⌊t * M⌋₊ : ℕ) : ℝ) ≤ t * M := Nat.floor_le htM0
          have hj₂ : t * M ≤ ((⌈t * M⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
          have hj₂' : ((⌈t * M⌉₊ : ℕ) : ℝ) < t * M + 1 := Nat.ceil_lt_add_one htM0
          have hj₁' : t * M < ((⌊t * M⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
          have hj₂M : ⌈t * M⌉₊ ≤ M := Nat.ceil_le.2 (by nlinarith [ht.2])
          have hj₁M : ⌊t * M⌋₊ ≤ M := (Nat.floor_le_ceil _).trans hj₂M
          have hx1 : ((⌊t * M⌋₊ : ℕ) : ℝ)/M ∈ Set.Icc (0:ℝ) 1 :=
            ⟨by positivity, by rw [div_le_one hMr]; exact_mod_cast hj₁M⟩
          have hx2 : ((⌈t * M⌉₊ : ℕ) : ℝ)/M ∈ Set.Icc (0:ℝ) 1 :=
            ⟨by positivity, by rw [div_le_one hMr]; exact_mod_cast hj₂M⟩
          have ht1 : ((⌊t * M⌋₊ : ℕ) : ℝ)/M ≤ t := by rw [div_le_iff₀ hMr]; linarith
          have ht2 : t ≤ ((⌈t * M⌉₊ : ℕ) : ℝ)/M := by rw [le_div_iff₀ hMr]; linarith
          have hd1 : dist t (((⌊t * M⌋₊ : ℕ) : ℝ)/M) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            have : t - ((⌊t * M⌋₊ : ℕ) : ℝ)/M = (t*M - ((⌊t * M⌋₊ : ℕ) : ℝ))/M := by field_simp
            rw [this]
            refine lt_of_le_of_lt ?_ hMδ
            exact div_le_div_of_nonneg_right (by linarith) hMr.le
          have hd2 : dist t (((⌈t * M⌉₊ : ℕ) : ℝ)/M) < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]
            have : -(t - ((⌈t * M⌉₊ : ℕ) : ℝ)/M) = (((⌈t * M⌉₊ : ℕ) : ℝ) - t*M)/M := by field_simp; ring
            rw [this]
            refine lt_of_le_of_lt ?_ hMδ
            exact div_le_div_of_nonneg_right (by linarith) hMr.le
          have h1 := hδF t ht _ hx2 hd2
          have h2 := hδF t ht _ hx1 hd1
          have e1 := hn _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj₂M))
          have e2 := hn _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj₁M))
          have m1 := hmono n (Y n ξ) _ _ ht2
          have m2 := hmono n (Y n ξ) _ _ ht1
          rw [Real.dist_eq, abs_lt] at h1 h2
          rw [abs_lt] at e1 e2
          rw [abs_le]
          constructor <;> linarith
        have hb0 : 0 ≤ uniformError (empiricalCdf (Y n ξ)) (condCdf lam T) := by
          unfold uniformError
          apply Real.sSup_nonneg
          rintro _ ⟨t, _, rfl⟩
          exact abs_nonneg _
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0]
        linarith
