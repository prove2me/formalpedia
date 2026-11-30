-- Prove2me | solution 1 for IncoherentPurity.Adaptive.Supplement.klDiv_compProd_le_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:17:59.677733+00:00
-- url     : https://prove2.me/submissions/3703594d-449c-4315-b057-9398908f63bb

import Mathlib.InformationTheory.KullbackLeibler.ChainRule

open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive.Supplement.KLCondAux

open Real Filter Topology

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun x => le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        congr 1; funext x; simp [ENNReal.ofReal_max]

/-- Fenchel–Young inequality for `klFun`. -/
lemma fenchel (t s : ℝ) (ht : 0 ≤ t) : t * s - (exp s - 1) ≤ InformationTheory.klFun t := by
  rw [InformationTheory.klFun_apply]
  rcases ht.eq_or_lt with h | h
  · subst h; simp; exact (exp_pos s).le
  · have h1 := add_one_le_exp (s - log t)
    have h2 : exp (s - log t) * t = exp s := by
      rw [exp_sub, exp_log h]; field_simp
    have h3 : t * (s - log t + 1) ≤ exp s := by
      rw [← h2, mul_comm (exp _)]; exact mul_le_mul_of_nonneg_left h1 h.le
    nlinarith [h3]

lemma split {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hac : μ ≪ ν) (h : α → ℝ) (hm : Measurable h) (C : ℝ)
    (hC : ∀ x, |h x| ≤ C) :
    Integrable (fun x => (μ.rnDeriv ν x).toReal * h x - (exp (h x) - 1)) ν ∧
    ∫ x, h x ∂μ - ∫ x, (exp (h x) - 1) ∂ν =
      ∫ x, ((μ.rnDeriv ν x).toReal * h x - (exp (h x) - 1)) ∂ν := by
  have hti : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hint1 : Integrable (fun x => (μ.rnDeriv ν x).toReal * h x) ν :=
    hti.mul_bdd hm.aestronglyMeasurable (c := C)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hint2 : Integrable (fun x => exp (h x) - 1) ν := by
    refine Integrable.of_bound (by fun_prop) (exp C + 1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have := exp_le_exp.2 ((le_abs_self (h x)).trans (hC x))
    have := exp_pos (h x)
    exact abs_le.2 ⟨by linarith [exp_pos C], by linarith⟩
  refine ⟨hint1.sub hint2, ?_⟩
  rw [integral_sub hint1 hint2, ← integral_rnDeriv_smul hac]
  simp only [smul_eq_mul]

/-- Easy direction of the variational formula. -/
lemma easy {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : α → ℝ) (hm : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    ENNReal.ofReal (∫ x, h x ∂μ - ∫ x, (exp (h x) - 1) ∂ν) ≤ InformationTheory.klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap; · rw [InformationTheory.klDiv_of_not_ac hac]; exact le_top
  obtain ⟨hint, heq⟩ := split μ ν hac h hm C hC
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, heq]
  refine (ofReal_integral_le hint).trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  exact fenchel _ (h x) ENNReal.toReal_nonneg

lemma base_nonneg (t s : ℝ) (h : (0 ≤ s ∧ exp s ≤ t) ∨ (s ≤ 0 ∧ t ≤ exp s)) :
    0 ≤ t * s - (exp s - 1) := by
  have h1 := add_one_le_exp (-s)
  have h2 : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have h3 : exp s * (-s + 1) ≤ exp s * exp (-s) :=
    mul_le_mul_of_nonneg_left h1 (exp_pos s).le
  rw [h2] at h3
  have h4 : exp s * s ≤ t * s := by
    rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact mul_le_mul_of_nonneg_right ht hs
    · exact mul_le_mul_of_nonpos_right ht hs
  nlinarith [h3, h4]

lemma clamp_cases (n x : ℝ) (hn : 0 ≤ n) :
    (0 ≤ max (-n) (min n x) ∧ max (-n) (min n x) ≤ x) ∨
    (max (-n) (min n x) ≤ 0 ∧ x ≤ max (-n) (min n x)) := by
  rcases le_total 0 x with hx | hx
  · exact Or.inl ⟨le_max_of_le_right (le_min hn hx), max_le (by linarith) (min_le_right _ _)⟩
  · exact Or.inr ⟨max_le (by linarith) (min_le_of_right_le hx),
      le_max_of_le_right (le_min (by linarith) le_rfl)⟩

/-- Hard direction of the variational formula. -/
lemma var {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (R : ℝ≥0∞)
    (hR : ∀ h : α → ℝ, Measurable h → ∀ C : ℝ, (∀ x, |h x| ≤ C) →
      ENNReal.ofReal (∫ x, h x ∂P - ∫ x, (exp (h x) - 1) ∂Q) ≤ R) :
    InformationTheory.klDiv P Q ≤ R := by
  by_cases hac : P ≪ Q
  swap
  · obtain ⟨S, hSm, hQS, hPS⟩ : ∃ S, MeasurableSet S ∧ Q S = 0 ∧ P S ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hac (Measure.AbsolutelyContinuous.mk fun s hs h0 => hcon s hs h0)
    have hpos : 0 < P.real S := ENNReal.toReal_pos hPS (measure_ne_top _ _)
    suffices R = ⊤ by simp [this]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((r : ℝ) / P.real S)
    have key := hR (S.indicator fun _ => (n : ℝ)) (measurable_const.indicator hSm) n
      (fun x => by by_cases hx : x ∈ S <;> simp [hx])
    have h1 : ∫ x, S.indicator (fun _ => (n : ℝ)) x ∂P = P.real S * n := by
      rw [integral_indicator_const _ hSm]; simp [smul_eq_mul]
    have h2 : ∫ x, (exp (S.indicator (fun _ => (n : ℝ)) x) - 1) ∂Q = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQS] with x hx
      simp [hx]
    rw [h1, h2, sub_zero] at key
    rw [div_lt_iff₀ hpos] at hn
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := by simp
      _ ≤ ENNReal.ofReal (P.real S * n) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ R := key
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  set t : α → ℝ := fun x => (P.rnDeriv Q x).toReal with ht
  have htm : Measurable t := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have ht0 : ∀ x, 0 ≤ t x := fun x => ENNReal.toReal_nonneg
  set hn : ℕ → α → ℝ := fun n x =>
    if t x = 0 then -(n : ℝ) else max (-(n : ℝ)) (min (n : ℝ) (log (t x))) with hhn
  set g : ℕ → α → ℝ := fun n x => t x * hn n x - (exp (hn n x) - 1) with hg
  have hnm : ∀ n, Measurable (hn n) := fun n =>
    Measurable.ite (measurableSet_eq_fun htm measurable_const) measurable_const
      (measurable_const.max (measurable_const.min (measurable_log.comp htm)))
  have hnb : ∀ n x, |hn n x| ≤ n := by
    intro n x
    simp only [hhn]
    split_ifs
    · simp
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
        (min_le_left _ _)⟩
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (htm.mul (hnm n)).sub ((measurable_exp.comp (hnm n)).sub measurable_const)
  have hg0 : ∀ n x, 0 ≤ g n x := by
    intro n x
    simp only [hg, hhn]
    split_ifs with h0
    · rw [h0]
      have : exp (-(n : ℝ)) ≤ 1 := exp_le_one_iff.2 (by simp)
      linarith
    · have htp : 0 < t x := lt_of_le_of_ne (ht0 x) (Ne.symm h0)
      apply base_nonneg
      rcases clamp_cases n (log (t x)) n.cast_nonneg with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, (exp_le_exp.2 b).trans (exp_log htp).le⟩
      · exact Or.inr ⟨a, (exp_log htp).symm.le.trans (exp_le_exp.2 b)⟩
  have hgt : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (InformationTheory.klFun (t x))) := by
    intro x
    by_cases h0 : t x = 0
    · have : (fun n => g n x) = fun n : ℕ => 1 - exp (-(n : ℝ)) := by
        funext n; simp only [hg, hhn, h0, if_true, zero_mul]; ring
      rw [this, h0, InformationTheory.klFun_zero]
      have := (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_sub
        (1 : ℝ)
      simpa using this
    · have htp : 0 < t x := lt_of_le_of_ne (ht0 x) (Ne.symm h0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|log (t x)|⌉₊] with n hn'
      have hl : |log (t x)| ≤ n := Nat.ceil_le.1 hn'
      have hc : max (-(n : ℝ)) (min (n : ℝ) (log (t x))) = log (t x) := by
        rw [abs_le] at hl
        rw [min_eq_right hl.2, max_eq_right hl.1]
      simp only [hg, hhn, if_neg h0, hc, exp_log htp, InformationTheory.klFun_apply]
      ring
  have key : ∀ n, ∫⁻ x, ENNReal.ofReal (g n x) ∂Q ≤ R := by
    intro n
    obtain ⟨hint, heq⟩ := split P Q hac (hn n) (hnm n) n (hnb n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hg0 n))]
    have := hR (hn n) (hnm n) n (hnb n)
    rw [heq] at this
    exact this
  calc ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (t x)) ∂Q
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂Q := by
        refine lintegral_congr fun x => ?_
        exact (((ENNReal.continuous_ofReal.tendsto _).comp (hgt x)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂Q) atTop :=
        lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp (hgm n)
    _ ≤ R := liminf_le_of_frequently_le' (Frequently.of_forall key)

end IncoherentPurity.Adaptive.Supplement.KLCondAux

open IncoherentPurity.Adaptive.Supplement

open Real in
theorem solution {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (lam : Measure X) [IsFiniteMeasure lam] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    InformationTheory.klDiv (lam ⊗ₘ κ) (lam ⊗ₘ η) ≤
      ∫⁻ x, InformationTheory.klDiv (κ x) (η x) ∂lam := by
  refine KLCondAux.var _ _ _ fun h hm C hC => ?_
  have hE : ∀ z, |exp (h z) - 1| ≤ exp C + 1 := fun z => by
    have := exp_le_exp.2 ((le_abs_self (h z)).trans (hC z))
    have := exp_pos (h z)
    exact abs_le.2 ⟨by linarith [exp_pos C], by linarith⟩
  have hEm : Measurable (fun z => exp (h z) - 1) := (measurable_exp.comp hm).sub measurable_const
  -- integrals over compProd, and integrability of the sections
  have inner : ∀ (ξ : Kernel X Y) [IsMarkovKernel ξ] (f : X × Y → ℝ) (D : ℝ),
      Measurable f → (∀ z, |f z| ≤ D) →
      Integrable (fun x => ∫ y, f (x, y) ∂(ξ x)) lam ∧
      ∫ z, f z ∂(lam ⊗ₘ ξ) = ∫ x, ∫ y, f (x, y) ∂(ξ x) ∂lam := by
    intro ξ _ f D hf hD
    refine ⟨Integrable.of_bound (hf.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      D (ae_of_all _ fun x => ?_), Measure.integral_compProd
        (Integrable.of_bound hf.aestronglyMeasurable D (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact hD z))⟩
    have := norm_integral_le_of_norm_le_const (μ := ξ x) (f := fun y => f (x, y))
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hD (x, y))
    simpa using this
  obtain ⟨hA, hAeq⟩ := inner κ h C hm hC
  obtain ⟨hB, hBeq⟩ := inner η (fun z => exp (h z) - 1) _ hEm hE
  rw [hAeq, hBeq, ← integral_sub hA hB]
  refine (KLCondAux.ofReal_integral_le (hA.sub hB)).trans (lintegral_mono fun x => ?_)
  exact KLCondAux.easy (κ x) (η x) (fun y => h (x, y)) (hm.comp measurable_prodMk_left) C
    (fun y => hC (x, y))
