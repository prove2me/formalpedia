-- Prove2me | solution 1 for Kyprianou.Ch04.idleOccupationIntegrandMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T08:18:00.649041+00:00
-- url     : https://prove2.me/submissions/6210b9c1-0b42-4ef0-856f-d317fd109bd6

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory AvramDividend.Classical Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hBV : L.BoundedVariation)
    (hd : 0 < L.drift)
    (w : Real) (hw : 0 ≤ w) :
    let supX : NNReal → Omega → Real :=
      fun t omega => sSup ((fun s : NNReal => L.X s omega) '' Set.Iic t)
    let W : NNReal → Omega → Real := fun t omega => max w (supX t omega) - L.X t omega
    ∀ omega : Omega, Measurable (fun t : Real =>
      if W (Real.toNNReal t) omega = 0 then (1 : ENNReal) else 0) := by
  intro supX W omega
  -- The path of the fixed sample point, and its running supremum.
  set g : NNReal → Real := fun s => L.X s omega with hgdef
  set S : NNReal → Real := fun s => sSup (g '' Set.Iic s) with hSdef
  -- Lemma A: a right-continuous `h : NNReal → Real` composed with `toNNReal`
  -- is measurable on `Real` (dyadic ceiling approximation from above).
  have hMeasRC : ∀ h : NNReal → Real,
      (∀ t, ContinuousWithinAt h (Set.Ici t) t) →
      Measurable (fun t : Real => h (Real.toNNReal t)) := by
    intro h hrc
    have hb : Measurable Real.toNNReal := measurable_real_toNNReal
    set B : ℕ → Real → NNReal := fun n t =>
      (⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊ : NNReal) * ((2:NNReal)^n)⁻¹ with hBdef
    have hB : ∀ n t, B n t
        = (⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊ : NNReal) * ((2:NNReal)^n)⁻¹ :=
      fun n t => rfl
    have hcoe : ∀ n t, ((B n t : NNReal) : ℝ)
        = (⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ := by
      intro n t
      simp only [hB n t, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
        NNReal.coe_natCast, NNReal.coe_ofNat]
    have hceil_ge : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
        x ≤ (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ := by
      intro n x hx
      have h2n : (0:ℝ) < (2:ℝ)^n := pow_pos (by norm_num) n
      calc x = ((2:ℝ)^n)⁻¹ * ((2:ℝ)^n * x) := by
              rw [inv_mul_cancel_left₀ (ne_of_gt h2n)]
        _ ≤ ((2:ℝ)^n)⁻¹ * (⌈(2:ℝ)^n * x⌉₊ : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.le_ceil _) (inv_nonneg.2 h2n.le)
        _ = (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ := mul_comm _ _
    have hceil_lim : ∀ (x : ℝ), 0 ≤ x →
        Tendsto (fun n => (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹) atTop (nhds x) := by
      intro x hx
      have h0 : ∀ n, 0 ≤ (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x :=
        fun n => sub_nonneg.2 (hceil_ge n x hx)
      have h1 : ∀ n, (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x ≤ (2⁻¹ : ℝ)^n := by
        intro n
        have h2n : (0:ℝ) < (2:ℝ)^n := pow_pos (by norm_num) n
        have hc : (⌈(2:ℝ)^n * x⌉₊ : ℝ) < (2:ℝ)^n * x + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg h2n.le hx)
        have hlt : (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ < x + ((2:ℝ)^n)⁻¹ := by
          have hmul := mul_lt_mul_of_pos_right hc (inv_pos.2 h2n)
          rw [add_mul] at hmul
          nth_rewrite 2 [mul_comm ((2:ℝ)^n) x] at hmul
          rw [mul_inv_cancel_right₀ (ne_of_gt h2n), one_mul] at hmul
          exact hmul
        have h2 : (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x ≤ ((2:ℝ)^n)⁻¹ := by
          linarith [hlt]
        nth_rewrite 2 [← inv_pow] at h2
        exact h2
      have hlim0 : Tendsto
          (fun n => (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x) atTop (nhds 0) :=
        squeeze_zero h0 h1
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hadd : Tendsto (fun n => x + ((⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x))
          atTop (nhds (x + 0)) :=
        tendsto_const_nhds.add hlim0
      simpa using hadd
    have hBge : ∀ n t, Real.toNNReal t ≤ B n t := by
      intro n t
      rw [← NNReal.coe_le_coe, hcoe n t]
      exact hceil_ge n (Real.toNNReal t : ℝ) (Real.toNNReal t).2
    have hBlim : ∀ t, Tendsto (fun n => B n t) atTop (nhds (Real.toNNReal t)) := by
      intro t
      refine NNReal.tendsto_coe.1 ?_
      simp only [hcoe]
      exact hceil_lim (Real.toNNReal t : ℝ) (Real.toNNReal t).2
    have hBmeas : ∀ n, Measurable (B n) := by
      intro n
      have h1 : Measurable (fun t : Real => ((Real.toNNReal t : NNReal) : ℝ)) :=
        hb.coe_nnreal_real
      have h2 : Measurable (fun t : Real => (2:ℝ)^n * (Real.toNNReal t : ℝ)) :=
        h1.const_mul _
      have h3 : Measurable (fun t : Real => ⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊) := by
        refine measurable_of_Iic (fun k => ?_)
        have heq : (fun t : Real => ⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊) ⁻¹' Set.Iic k
            = {t : Real | (2:ℝ)^n * (Real.toNNReal t : ℝ) ≤ (k : ℝ)} := by
          ext t
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, Nat.ceil_le]
        rw [heq]
        exact h2 measurableSet_Iic
      have h4 : Measurable (fun t : Real =>
          ((⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊ : ℕ) : NNReal)) :=
        (continuous_of_discreteTopology.measurable).comp h3
      exact h4.mul_const _
    have hBh : ∀ n, Measurable (fun t : Real => h (B n t)) := by
      intro n
      have hcnt : (Set.range (B n)).Countable := by
        refine Set.Countable.mono ?_
          (Set.countable_range (fun k : ℕ => (k : NNReal) * ((2:NNReal)^n)⁻¹))
        rintro x ⟨t, rfl⟩
        exact ⟨⌈(2:ℝ)^n * (Real.toNNReal t : ℝ)⌉₊, by rw [hB n t]⟩
      have hpre : ∀ U : Set Real, (fun t : Real => h (B n t)) ⁻¹' U
          = ⋃ q ∈ Set.range (B n), (B n ⁻¹' {q} ∩ (fun _ : Real => h q) ⁻¹' U) := by
        intro U
        ext t
        constructor
        · intro ht
          exact Set.mem_biUnion ⟨t, rfl⟩ ⟨Set.mem_singleton _, ht⟩
        · intro ht
          rw [Set.mem_iUnion₂] at ht
          obtain ⟨q, ⟨t', ht'⟩, h1, h2⟩ := ht
          have hBt : B n t = q := by simpa using h1
          show h (B n t) ∈ U
          rw [hBt]
          exact h2
      have hkey : ∀ U : Set Real, MeasurableSet U →
          MeasurableSet ((fun t : Real => h (B n t)) ⁻¹' U) := by
        intro U hU
        rw [hpre U]
        exact MeasurableSet.biUnion hcnt
          (fun q _ => (hBmeas n (measurableSet_singleton q)).inter
            (measurable_const hU))
      exact hkey
    exact measurable_of_tendsto_metrizable hBh
      (tendsto_pi_nhds.2 (fun t =>
        Filter.Tendsto.comp (hrc (Real.toNNReal t))
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hBlim t) (Filter.Eventually.of_forall (fun n => hBge n t)))))
  -- Lemma B: the path is bounded above on every `Iic T` (finite subcover from
  -- right-continuity and left limits).
  have hBdd : ∀ T : NNReal, BddAbove (g '' Set.Iic T) := by
    intro T
    have key : ∀ t : NNReal, ∃ (U : Set NNReal) (M : ℝ),
        IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, g s < M := by
      intro t
      have hr1 : (g ⁻¹' Set.Iio (g t + 1)) ∈ nhdsWithin t (Set.Ici t) :=
        (L.rightCont omega t) (isOpen_Iio.mem_nhds (Set.mem_Iio.2 (lt_add_one _)))
      rw [mem_nhdsWithin] at hr1
      obtain ⟨U, hUopen, htU, hUsub⟩ := hr1
      by_cases ht0 : t = 0
      · refine ⟨U, g t + 1, hUopen, htU, fun s hs => ?_⟩
        have hmem : s ∈ U ∩ Set.Ici t := ⟨hs, by rw [ht0]; exact Set.mem_Ici.2 zero_le⟩
        exact hUsub hmem
      · have ht0' : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
        obtain ⟨l, hl⟩ := L.leftLim omega t ht0'
        have hl1 : (g ⁻¹' Set.Iio (l + 1)) ∈ nhdsWithin t (Set.Iio t) :=
          hl (isOpen_Iio.mem_nhds (Set.mem_Iio.2 (lt_add_one _)))
        rw [mem_nhdsWithin] at hl1
        obtain ⟨V, hVopen, htV, hVsub⟩ := hl1
        refine ⟨U ∩ V, max (g t + 1) (l + 1), hUopen.inter hVopen, ⟨htU, htV⟩,
          fun s hs => ?_⟩
        by_cases hts : t ≤ s
        · have hlt : g s < g t + 1 := hUsub ⟨hs.1, hts⟩
          exact hlt.trans_le (le_max_left _ _)
        · have hlt : g s < l + 1 := hVsub ⟨hs.2, lt_of_not_ge hts⟩
          exact hlt.trans_le (le_max_right _ _)
    choose U M hUopen htU hsub using key
    have hcomp : IsCompact (Set.Iic T) := by
      have hIic : Set.Iic T = Set.Icc (0 : NNReal) T := by
        ext s
        simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
      rw [hIic]
      exact isCompact_Icc
    obtain ⟨Fc, hFcov⟩ := hcomp.elim_finite_subcover U
      (fun t => hUopen t) (fun s _ => Set.mem_iUnion.2 ⟨s, htU s⟩)
    refine ⟨Fc.sum (fun t => max (M t) 0), ?_⟩
    rintro y ⟨s, hs, rfl⟩
    obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.1 (hFcov hs)
    exact (hsub t s hst).le.trans ((le_max_left (M t) 0).trans
      (Finset.single_le_sum (fun i _ => le_max_right (M i) 0) htF))
  -- Lemma C: the running supremum is right-continuous.
  have hSmono : Monotone S := by
    intro a b hab
    exact csSup_le_csSup (hBdd b)
      ⟨g 0, 0, Set.mem_Iic.2 zero_le, rfl⟩
      (Set.image_mono (Set.Iic_subset_Iic.2 hab))
  have hmem : ∀ s, g s ≤ S s :=
    fun s => le_csSup (hBdd s) ⟨s, Set.mem_Iic.2 le_rfl, rfl⟩
  have hSrc : ∀ T, ContinuousWithinAt S (Set.Ici T) T := by
    intro T
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hδ : ∃ δ > 0, ∀ r ∈ Set.Ici T, dist r T < δ →
        dist (g r) (g T) < ε / 2 := by
      obtain ⟨δ, hδ, hδε⟩ := (Metric.continuousWithinAt_iff.1 (L.rightCont omega T))
        (ε / 2) (half_pos hε)
      exact ⟨δ, hδ, fun r hr hd => hδε hr hd⟩
    obtain ⟨δ, hδ, hδε⟩ := hδ
    refine ⟨δ, hδ, ?_⟩
    intro s hsIci hsdist
    have hmono : S T ≤ S s := hSmono hsIci
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono)]
    have hle : S s ≤ S T + ε / 2 := by
      show sSup (g '' Set.Iic s) ≤ S T + ε / 2
      have hne : (g '' Set.Iic s).Nonempty := ⟨g 0, 0, Set.mem_Iic.2 zero_le, rfl⟩
      apply csSup_le hne
      rintro y ⟨r, hr, rfl⟩
      by_cases hrT : r ≤ T
      · exact (le_csSup (hBdd T) ⟨r, Set.mem_Iic.2 hrT, rfl⟩).trans
          (le_add_of_nonneg_right (half_pos hε).le)
      · have hrT' : T < r := lt_of_not_ge hrT
        have hdistr : dist r T < δ := by
          have h1 : dist r T = (r : ℝ) - (T : ℝ) := by
            rw [NNReal.dist_eq]
            exact abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hrT'.le))
          have h2 : dist s T = (s : ℝ) - (T : ℝ) := by
            rw [NNReal.dist_eq]
            exact abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hsIci))
          rw [h1]
          exact lt_of_le_of_lt (sub_le_sub_right (by exact_mod_cast hr) (T : ℝ))
            (h2 ▸ hsdist)
        have hgr : dist (g r) (g T) < ε / 2 := hδε r hrT'.le hdistr
        rw [Real.dist_eq] at hgr
        have hlt : g r < g T + ε / 2 := by linarith [abs_lt.1 hgr]
        exact hlt.le.trans (by linarith [hmem T])
    linarith [hle, hmono]
  -- Assembly: `W` composed with `toNNReal` is measurable, then take the
  -- indicator of its zero set.
  have hW : Measurable (fun t : Real =>
      max w (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic (Real.toNNReal t)))
        - L.X (Real.toNNReal t) omega) :=
    (measurable_const.max (hMeasRC S hSrc)).sub
      (hMeasRC g (fun t => L.rightCont omega t))
  have hset : MeasurableSet {t : Real |
      max w (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic (Real.toNNReal t)))
        - L.X (Real.toNNReal t) omega = 0} :=
    measurableSet_eq_fun hW measurable_const
  have hfun : (fun t : Real =>
        if max w (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic (Real.toNNReal t)))
            - L.X (Real.toNNReal t) omega = 0
          then (1 : ENNReal) else 0)
      = {t : Real | max w (sSup ((fun s : NNReal => L.X s omega) ''
            Set.Iic (Real.toNNReal t))) - L.X (Real.toNNReal t) omega = 0}.indicator
          (fun _ => (1 : ENNReal)) := by
    funext t
    by_cases h : max w (sSup ((fun s : NNReal => L.X s omega) ''
        Set.Iic (Real.toNNReal t))) - L.X (Real.toNNReal t) omega = 0
    · rw [if_pos h, Set.indicator_of_mem (show t ∈ {t : Real | max w (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic (Real.toNNReal t))) - L.X (Real.toNNReal t) omega = 0} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show t ∉ {t : Real | max w (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic (Real.toNNReal t))) - L.X (Real.toNNReal t) omega = 0} from h)]
  show Measurable (fun t : Real =>
    if max w (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic (Real.toNNReal t)))
      - L.X (Real.toNNReal t) omega = 0 then (1 : ENNReal) else 0)
  rw [hfun]
  exact measurable_const.indicator hset
