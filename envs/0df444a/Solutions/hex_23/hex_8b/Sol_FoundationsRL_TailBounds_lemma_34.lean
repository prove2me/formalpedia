-- Prove2me | solution 1 for FoundationsRL.TailBounds.lemma_34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:49:14.695152+00:00
-- url     : https://prove2.me/submissions/64d94a9b-3fcc-4d82-9ab4-826837c87fae

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace L34Aux

/-- pull-out property for the conditional Lebesgue expectation -/
theorem lintegral_mul_condLExp {Ω : Type*} {m m' : MeasurableSpace Ω} (μ : Measure[m] Ω)
    (hm : m' ≤ m) [SigmaFinite (μ.trim hm)] {g f : Ω → ℝ≥0∞}
    (hg : Measurable[m'] g) (hf : Measurable[m] f) :
    ∫⁻ ω, g ω * f ω ∂μ = ∫⁻ ω, g ω * condLExp m' μ f ω ∂μ := by
  have hc : Measurable[m] (condLExp m' μ f) := measurable_condLExp' _ _ _
  have h1 : ∫⁻ ω, g ω * f ω ∂μ = ∫⁻ ω, g ω ∂((μ.withDensity f).trim hm) := by
    rw [lintegral_trim hm hg, lintegral_withDensity_eq_lintegral_mul μ hf (hg.mono hm le_rfl)]
    simp only [Pi.mul_apply, mul_comm]
  have h2 : ∫⁻ ω, g ω * condLExp m' μ f ω ∂μ =
      ∫⁻ ω, g ω ∂((μ.withDensity (condLExp m' μ f)).trim hm) := by
    rw [lintegral_trim hm hg, lintegral_withDensity_eq_lintegral_mul μ hc (hg.mono hm le_rfl)]
    simp only [Pi.mul_apply, mul_comm]
  have h3 : (μ.withDensity f).trim hm = (μ.withDensity (condLExp m' μ f)).trim hm := by
    ext s hs
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
      withDensity_apply _ (hm s hs), setLIntegral_condLExp hm]
    exact hs
  rw [h1, h2, h3]

/-- finite-horizon Ville inequality for an `ℝ≥0∞`-valued supermartingale (in integrated form) -/
theorem ville_finite {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (W : ℕ → Ω → ℝ≥0∞) (T : ℕ)
    (hW : ∀ n ≤ T, Measurable[ℱ n] (W n))
    (hsup : ∀ n < T, ∀ s, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, W (n + 1) ω ∂μ ≤ ∫⁻ ω in s, W n ω ∂μ) (c : ℝ≥0∞) :
    c * μ {ω | ∃ n ≤ T, c ≤ W n ω} ≤ ∫⁻ ω, W 0 ω ∂μ := by
  have hA : ∀ k ≤ T, MeasurableSet[ℱ k] {ω | ∀ n ≤ k, W n ω < c} := by
    intro k hk
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => ?_
    exact (measurableSet_lt ((hW n (hn.trans hk)).mono (ℱ.mono hn) le_rfl) measurable_const)
  have key : ∀ k ≤ T, c * μ {ω | ∃ n ≤ k, c ≤ W n ω} +
      ∫⁻ ω in {ω | ∀ n ≤ k, W n ω < c}, W k ω ∂μ ≤ ∫⁻ ω, W 0 ω ∂μ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hm0 : Measurable[m] (W 0) := (hW 0 (Nat.zero_le _)).mono (ℱ.le 0) le_rfl
      have e1 : {ω | ∃ n ≤ 0, c ≤ W n ω} = {ω | c ≤ W 0 ω} := by ext; simp
      have e2 : {ω | ∀ n ≤ 0, W n ω < c} = {ω | c ≤ W 0 ω}ᶜ := by ext; simp
      rw [e1, e2]
      have hs : MeasurableSet {ω | c ≤ W 0 ω} := measurableSet_le measurable_const hm0
      refine le_trans ?_ (lintegral_add_compl (μ := μ) (fun ω => W 0 ω) hs).le
      refine add_le_add_left ?_ _
      calc c * μ {ω | c ≤ W 0 ω} = ∫⁻ _ in {ω | c ≤ W 0 ω}, c ∂μ := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω in {ω | c ≤ W 0 ω}, W 0 ω ∂μ :=
            setLIntegral_mono hm0 (fun ω hω => hω)
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hmk1 : Measurable[m] (W (k+1)) := (hW (k+1) hk).mono (ℱ.le _) le_rfl
      set A := {ω | ∀ n ≤ k, W n ω < c}
      set B := {ω | c ≤ W (k+1) ω}
      have hB : MeasurableSet B := measurableSet_le measurable_const hmk1
      have hAk : MeasurableSet[ℱ k] A := hA k (by omega)
      have eA : {ω | ∀ n ≤ k + 1, W n ω < c} = A \ B := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A, B, not_le]
        constructor
        · intro h; exact ⟨fun n hn => h n (by omega), h (k+1) le_rfl⟩
        · rintro ⟨h1, h2⟩ n hn
          rcases Nat.lt_or_ge n (k+1) with h | h
          · exact h1 n (by omega)
          · obtain rfl : n = k + 1 := by omega
            exact h2
      have eB : {ω | ∃ n ≤ k + 1, c ≤ W n ω} ⊆ {ω | ∃ n ≤ k, c ≤ W n ω} ∪ (A ∩ B) := by
        rintro ω ⟨n, hn, hc⟩
        by_cases h : ∃ n ≤ k, c ≤ W n ω
        · exact Or.inl h
        · right
          push Not at h
          refine ⟨h, ?_⟩
          rcases Nat.lt_or_ge n (k+1) with h' | h'
          · exact absurd hc (not_le.2 (h n (by omega)))
          · obtain rfl : n = k + 1 := by omega
            exact hc
      have hsplit := lintegral_inter_add_sdiff (μ := μ) (fun ω => W (k+1) ω) A hB
      have hcB : c * μ (A ∩ B) ≤ ∫⁻ ω in A ∩ B, W (k+1) ω ∂μ := by
        calc c * μ (A ∩ B) = ∫⁻ _ in A ∩ B, c ∂μ := by rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ ω in A ∩ B, W (k+1) ω ∂μ := setLIntegral_mono hmk1 (fun ω hω => hω.2)
      have hstep := hsup k (by omega) A hAk
      rw [eA]
      calc c * μ {ω | ∃ n ≤ k + 1, c ≤ W n ω} + ∫⁻ ω in A \ B, W (k + 1) ω ∂μ
          ≤ c * (μ {ω | ∃ n ≤ k, c ≤ W n ω} + μ (A ∩ B)) + ∫⁻ ω in A \ B, W (k + 1) ω ∂μ := by
            gcongr
            exact (measure_mono eB).trans (measure_union_le _ _)
        _ = c * μ {ω | ∃ n ≤ k, c ≤ W n ω} + (c * μ (A ∩ B) + ∫⁻ ω in A \ B, W (k + 1) ω ∂μ) := by
            rw [mul_add, add_assoc]
        _ ≤ c * μ {ω | ∃ n ≤ k, c ≤ W n ω} + ∫⁻ ω in A, W (k + 1) ω ∂μ := by
            gcongr
            rw [← hsplit]
            gcongr
        _ ≤ c * μ {ω | ∃ n ≤ k, c ≤ W n ω} + ∫⁻ ω in A, W k ω ∂μ := by gcongr
        _ ≤ ∫⁻ ω, W 0 ω ∂μ := ih
  exact le_trans le_self_add (key T le_rfl)

theorem log_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ENNReal.log (∏ i ∈ s, f i) = ∑ i ∈ s, ENNReal.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.log_mul_add, ih]

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

end L34Aux

open L34Aux in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (T : ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (X t))
    (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ T' ≤ T,
        ((∑ t ∈ Finset.Icc 1 T', X t ω : ℝ) : EReal) ≤
          (∑ t ∈ Finset.Icc 1 T',
              ENNReal.log (condLExp (ℱ (t - 1)) μ (fun ω' => ENNReal.ofReal (Real.exp (X t ω'))) ω))
            + ((Real.log δ⁻¹ : ℝ) : EReal)} := by
  set e : ℕ → Ω → ℝ≥0∞ := fun t ω => ENNReal.ofReal (Real.exp (X t ω)) with he_def
  set C : ℕ → Ω → ℝ≥0∞ := fun t => condLExp (ℱ (t - 1)) μ (e t) with hC_def
  set W : ℕ → Ω → ℝ≥0∞ := fun n ω => ∏ t ∈ Finset.Icc 1 n, e t ω * (C t ω)⁻¹ with hW_def
  set S := {ω | ∀ T' ≤ T,
        ((∑ t ∈ Finset.Icc 1 T', X t ω : ℝ) : EReal) ≤
          (∑ t ∈ Finset.Icc 1 T',
              ENNReal.log (condLExp (ℱ (t - 1)) μ (fun ω' => ENNReal.ofReal (Real.exp (X t ω'))) ω))
            + ((Real.log δ⁻¹ : ℝ) : EReal)} with hS_def
  have he_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ t] (e t) := fun t ht =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX t ht).measurable)
  have hC_meas : ∀ t, Measurable[ℱ (t - 1)] (C t) := fun t => measurable_condLExp _ _ _
  have he_pos : ∀ t ω, e t ω ≠ 0 := fun t ω => by
    simp [he_def, Real.exp_pos]
  -- measurability of W
  have hW_meas : ∀ n ≤ T, Measurable[ℱ n] (W n) := by
    intro n hn
    refine Finset.measurable_prod _ fun t ht => ?_
    have ht' : t ∈ Finset.Icc 1 T := by simp at ht ⊢; omega
    have h1 : t ≤ n := (Finset.mem_Icc.1 ht).2
    exact ((he_meas t ht').mono (ℱ.mono h1) le_rfl).mul
      (((hC_meas t).mono (ℱ.mono (by omega)) le_rfl).inv)
  -- supermartingale step
  have hsup : ∀ n < T, ∀ s, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, W (n + 1) ω ∂μ ≤ ∫⁻ ω in s, W n ω ∂μ := by
    intro n hn s hs
    have hn1 : n + 1 ∈ Finset.Icc 1 T := by simp; omega
    have hCn : C (n + 1) = condLExp (ℱ n) μ (e (n + 1)) := by simp [hC_def]
    have hg : Measurable[ℱ n] (s.indicator (fun ω => W n ω * (C (n + 1) ω)⁻¹)) := by
      refine Measurable.indicator ?_ hs
      exact (hW_meas n hn.le).mul (by rw [hCn]; exact (measurable_condLExp _ _ _).inv)
    have hf : Measurable[m] (e (n + 1)) := (he_meas _ hn1).mono (ℱ.le _) le_rfl
    have hpull := lintegral_mul_condLExp μ (ℱ.le n) hg hf
    have hWs : ∀ ω, W (n + 1) ω = W n ω * (e (n + 1) ω * (C (n + 1) ω)⁻¹) := fun ω => by
      simp only [hW_def]
      rw [Finset.prod_Icc_succ_top (by omega)]
    calc ∫⁻ ω in s, W (n + 1) ω ∂μ
        = ∫⁻ ω, s.indicator (fun ω => W n ω * (C (n + 1) ω)⁻¹) ω * e (n + 1) ω ∂μ := by
          rw [← lintegral_indicator ((ℱ.le n) s hs)]
          congr 1; funext ω
          by_cases hω : ω ∈ s
          · simp only [Set.indicator_of_mem hω, hWs]; ring
          · simp [Set.indicator_of_notMem hω]
      _ = ∫⁻ ω, s.indicator (fun ω => W n ω * (C (n + 1) ω)⁻¹) ω *
            condLExp (ℱ n) μ (e (n + 1)) ω ∂μ := hpull
      _ ≤ ∫⁻ ω, s.indicator (W n) ω ∂μ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ s
          · simp only [Set.indicator_of_mem hω]
            rw [← hCn, mul_assoc]
            calc W n ω * ((C (n + 1) ω)⁻¹ * C (n + 1) ω) ≤ W n ω * 1 := by
                  gcongr; exact ENNReal.inv_mul_le_one _
              _ = W n ω := mul_one _
          · simp [Set.indicator_of_notMem hω]
      _ = ∫⁻ ω in s, W n ω ∂μ := lintegral_indicator ((ℱ.le n) s hs) _
  -- Ville
  set c : ℝ≥0∞ := ENNReal.ofReal δ⁻¹ with hc_def
  have hville := ville_finite μ ℱ W T hW_meas hsup c
  have hW0 : ∫⁻ ω, W 0 ω ∂μ = 1 := by simp [hW_def]
  rw [hW0] at hville
  set bad := {ω | ∃ n ≤ T, c ≤ W n ω}
  have hbad : μ bad ≤ ENNReal.ofReal δ := by
    have : μ bad ≤ c⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by rw [mul_comm]; exact hville)
    rwa [hc_def, ENNReal.ofReal_inv_of_pos hδ, inv_inv] at this
  -- null set where some C t vanishes
  set N := ⋃ t ∈ Finset.Icc 1 T, {ω | C t ω = 0}
  have hN : μ N = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun t ht => ?_
    have hs : MeasurableSet[ℱ (t - 1)] {ω | C t ω = 0} :=
      (hC_meas t) (measurableSet_singleton 0)
    have h1 : ∫⁻ ω in {ω | C t ω = 0}, e t ω ∂μ = 0 := by
      rw [← setLIntegral_condLExp (ℱ.le (t - 1)) μ (e t) hs]
      refine le_antisymm (le_trans (setLIntegral_mono measurable_const
        (fun ω hω => le_of_eq hω)) (by simp)) bot_le
    have hfm : Measurable[m] (e t) := (he_meas t ht).mono (ℱ.le t) le_rfl
    have h2 := (lintegral_eq_zero_iff hfm).1 h1
    have h3 : μ.restrict {ω | C t ω = 0} Set.univ = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at h2
      convert h2 using 2
      ext ω; simp [he_pos t ω]
    rwa [Measure.restrict_apply_univ] at h3
  have hsub : Sᶜ ⊆ bad ∪ N := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨hb, hn⟩ := hcon
    apply hω
    intro T' hT'
    have hWlt : W T' ω < c := by
      by_contra h; exact hb ⟨T', hT', not_lt.1 h⟩
    have hCne : ∀ t ∈ Finset.Icc 1 T', C t ω ≠ 0 := by
      intro t ht h0
      apply hn
      simp only [N, Set.mem_iUnion]
      exact ⟨t, by simp at ht ⊢; omega, h0⟩
    change ((∑ t ∈ Finset.Icc 1 T', X t ω : ℝ) : EReal) ≤
      ∑ t ∈ Finset.Icc 1 T', ENNReal.log (C t ω) + ((Real.log δ⁻¹ : ℝ) : EReal)
    have hL : ((∑ t ∈ Finset.Icc 1 T', X t ω : ℝ) : EReal) =
        ENNReal.log (∏ t ∈ Finset.Icc 1 T', e t ω) := by
      rw [log_prod, coe_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [he_def, ENNReal.log_ofReal_of_pos (Real.exp_pos _)]
    rw [hL, ← log_prod, ← ENNReal.log_ofReal_of_pos (inv_pos.2 hδ), ← ENNReal.log_mul_add]
    apply ENNReal.log_le_log
    have hc0 : c ≠ 0 := by simp [hc_def, hδ]
    by_cases htop : ∃ t ∈ Finset.Icc 1 T', C t ω = ⊤
    · obtain ⟨i, hi, hi'⟩ := htop
      have hP : ∏ t ∈ Finset.Icc 1 T', C t ω = ⊤ := WithTop.prod_eq_top hi hi' hCne
      rw [hP, ENNReal.top_mul (by simpa [hc_def] using hc0)]
      exact le_top
    · push Not at htop
      have : ∏ t ∈ Finset.Icc 1 T', e t ω =
          W T' ω * ∏ t ∈ Finset.Icc 1 T', C t ω := by
        simp only [hW_def]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [mul_assoc, ENNReal.inv_mul_cancel (hCne t ht) (htop t ht), mul_one]
      rw [this, mul_comm (∏ t ∈ Finset.Icc 1 T', C t ω)]
      gcongr
  have h1 : (1 : ℝ≥0∞) ≤ μ S + ENNReal.ofReal δ := by
    calc (1 : ℝ≥0∞) = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ S + μ Sᶜ := measure_union_le _ _
      _ ≤ μ S + (μ bad + μ N) := by gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ μ S + ENNReal.ofReal δ := by rw [hN, add_zero]; gcongr
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_one] at h2
  simp only [Measure.real]
  linarith
