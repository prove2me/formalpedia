-- Prove2me | solution 1 for NSChernoff.appendix_step3_upper
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:31:10.956142+00:00
-- url     : https://prove2.me/submissions/e53250a3-600f-49e9-a906-a2d2916c8fa3

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical
import Theorems.hex_6f.hex_51.Thm_NSChernoff_eq_7

open MeasureTheory NSChernoff
open scoped ENNReal

private lemma lintegral_pi_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → Ω → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ ω, ∏ j : Fin n, f j (ω j) ∂(prodMeasure μ n) = ∏ j : Fin n, ∫⁻ x, f j x ∂μ
  | 0, _, _ => by
      simp [prodMeasure]
  | n + 1, f, hf => by
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
      have hprod_meas : Measurable (fun ω : Fin (n + 1) → Ω => ∏ j : Fin (n + 1), f j (ω j)) :=
        Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
      have h1 : ∫⁻ ω, ∏ j : Fin (n + 1), f j (ω j) ∂(prodMeasure μ (n + 1)) =
          ∫⁻ p : Ω × (Fin n → Ω), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
            ∂(μ.prod (prodMeasure μ n)) := by
        rw [← hmp.lintegral_comp hprod_meas]
        refine lintegral_congr fun p => ?_
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
      rw [h1]
      have h_pair_meas : Measurable (fun p : Ω × (Fin n → Ω) =>
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ =>
            (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
      rw [lintegral_prod _ h_pair_meas.aemeasurable]
      have h_inner : ∀ x : Ω,
          ∫⁻ y : Fin n → Ω, f 0 x * ∏ j : Fin n, f j.succ (y j) ∂(prodMeasure μ n) =
            f 0 x * ∏ j : Fin n, ∫⁻ z, f j.succ z ∂μ := by
        intro x
        rw [lintegral_const_mul _
          (Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)),
          lintegral_pi_prod μ n (fun j => f j.succ) (fun j => hf j.succ)]
      simp_rw [h_inner]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma prodMeasure_withDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p : Ω → ℝ≥0∞) (hp : Measurable p) (n : ℕ)
    [IsFiniteMeasure (μ.withDensity p)] :
    prodMeasure (μ.withDensity p) n = (prodMeasure μ n).withDensity (fun ω => ∏ j, p (ω j)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h_ind : ∀ ω : Fin n → Ω,
      (Set.univ.pi s).indicator (fun ω => ∏ j, p (ω j)) ω =
        ∏ j : Fin n, (s j).indicator p (ω j) := by
    intro ω
    by_cases hω : ω ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hω j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hω]
      simp only [Set.mem_univ_pi, not_forall] at hω
      obtain ⟨j, hj⟩ := hω
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj p)
  simp_rw [h_ind]
  rw [lintegral_pi_prod μ n (fun j => (s j).indicator p) (fun j => hp.indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hs j), withDensity_apply _ (hs j)]

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ}
    (hr : 0 < r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ih]

private lemma min_le_rpow_mul_rpow (a b : ℝ≥0∞) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min a b ≤ b ^ s * a ^ (1 - s) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  calc min a b
      = min a b ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ = min a b ^ (s + (1 - s)) := by ring_nf
    _ = min a b ^ s * min a b ^ (1 - s) := ENNReal.rpow_add_of_nonneg _ _ hs0 h1s
    _ ≤ b ^ s * a ^ (1 - s) := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_left _ _

private lemma ereal_coe_mul_le {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  cases x <;> cases y
  · exact le_rfl
  · rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  · rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  · exact absurd hxy (by simp)
  · rw [← EReal.coe_mul, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) hc)
  · rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
  · exact absurd hxy (by simp)
  · exact absurd hxy (by simp)
  · exact le_rfl

private lemma normLog_pow_le {n : ℕ} (hn : 1 ≤ n) {x a : ℝ≥0∞} (hxa : x ≤ a ^ n) :
    normLog n x ≤ ENNReal.log a := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  unfold normLog
  have hlog : ENNReal.log x ≤ ENNReal.log (a ^ n) := ENNReal.log_monotone hxa
  have h1 : (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log x ≤
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a ^ n) :=
    ereal_coe_mul_le hinv_pos.le hlog
  refine h1.trans ?_
  by_cases ha0 : a = 0
  · subst ha0
    have h0n : (0 : ℝ≥0∞) ^ n = 0 := zero_pow (by omega)
    rw [h0n, ENNReal.log_zero]
    rw [EReal.coe_mul_bot_of_pos hinv_pos]
  by_cases ha_top : a = ⊤
  · subst ha_top
    rw [ENNReal.log_top]
    exact le_top
  rw [ENNReal.log_pow]
  have hlog_ne_bot : ENNReal.log a ≠ ⊥ := by
    intro h
    exact ha0 (ENNReal.log_eq_bot_iff.mp h)
  have hlog_ne_top : ENNReal.log a ≠ ⊤ := by
    intro h
    exact ha_top (ENNReal.log_eq_top_iff.mp h)
  lift ENNReal.log a to ℝ using ⟨hlog_ne_top, hlog_ne_bot⟩ with r
  rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', one_mul]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (n : ℕ) (hn : 1 ≤ n) :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) ≤
          affinity P0 P1 s ^ n) ∧
      normLog n (testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)) ≤
        chernoffExponent P0 P1 := by
  let μ : Measure Ω := P0 + P1
  have hP0_ac : P0 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hP1_ac : P1 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hP0_wd : P0 = μ.withDensity (dens0 P0 P1) := (Measure.withDensity_rnDeriv_eq P0 μ hP0_ac).symm
  have hP1_wd : P1 = μ.withDensity (dens1 P0 P1) := (Measure.withDensity_rnDeriv_eq P1 μ hP1_ac).symm
  have hp0_meas : Measurable (dens0 P0 P1) := Measure.measurable_rnDeriv _ _
  have hp1_meas : Measurable (dens1 P0 P1) := Measure.measurable_rnDeriv _ _
  have hP0n_wd : prodMeasure P0 n =
      (prodMeasure μ n).withDensity (fun ω => ∏ j, dens0 P0 P1 (ω j)) := by
    have : IsFiniteMeasure (μ.withDensity (dens0 P0 P1)) := hP0_wd ▸ inferInstance
    conv_lhs => rw [hP0_wd]
    exact prodMeasure_withDensity μ (dens0 P0 P1) hp0_meas n
  have hP1n_wd : prodMeasure P1 n =
      (prodMeasure μ n).withDensity (fun ω => ∏ j, dens1 P0 P1 (ω j)) := by
    have : IsFiniteMeasure (μ.withDensity (dens1 P0 P1)) := hP1_wd ▸ inferInstance
    conv_lhs => rw [hP1_wd]
    exact prodMeasure_withDensity μ (dens1 P0 P1) hp1_meas n
  have hp0n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, dens0 P0 P1 (ω j)) :=
    Finset.measurable_prod _ fun j _ => hp0_meas.comp (measurable_pi_apply j)
  have hp1n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, dens1 P0 P1 (ω j)) :=
    Finset.measurable_prod _ fun j _ => hp1_meas.comp (measurable_pi_apply j)
  have h_eq7 := NSChernoff.eq_7 (prodMeasure P0 n) (prodMeasure P1 n) (prodMeasure μ n)
    (fun ω => ∏ j, dens0 P0 P1 (ω j)) (fun ω => ∏ j, dens1 P0 P1 (ω j))
    hp0n_meas hp1n_meas hP0n_wd hP1n_wd
  have h_errSum : testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) =
      ∫⁻ ω, min (∏ j, dens0 P0 P1 (ω j)) (∏ j, dens1 P0 P1 (ω j)) ∂(prodMeasure μ n) := by
    have h2 : testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) =
        2 * testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) := by
      unfold testErrSum testErr
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [h2, mlTest, h_eq7.2, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h_part_a : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) ≤
        affinity P0 P1 s ^ n := by
    intro s hs
    rw [h_errSum]
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    calc ∫⁻ ω, min (∏ j, dens0 P0 P1 (ω j)) (∏ j, dens1 P0 P1 (ω j)) ∂(prodMeasure μ n)
        ≤ ∫⁻ ω, (∏ j, dens1 P0 P1 (ω j)) ^ s *
            (∏ j, dens0 P0 P1 (ω j)) ^ (1 - s) ∂(prodMeasure μ n) :=
          lintegral_mono fun ω => min_le_rpow_mul_rpow _ _ hs.1.le hs.2.le
      _ = ∫⁻ ω, ∏ j : Fin n,
            (dens1 P0 P1 (ω j) ^ s * dens0 P0 P1 (ω j) ^ (1 - s)) ∂(prodMeasure μ n) := by
          refine lintegral_congr fun ω => ?_
          rw [finset_prod_rpow_of_pos _ _ hs.1, finset_prod_rpow_of_pos _ _ h1s_pos,
            Finset.prod_mul_distrib]
      _ = ∏ _j : Fin n,
            ∫⁻ x, dens1 P0 P1 x ^ s * dens0 P0 P1 x ^ (1 - s) ∂μ :=
          lintegral_pi_prod μ n (fun _ x => dens1 P0 P1 x ^ s * dens0 P0 P1 x ^ (1 - s))
            (fun _ => (hp1_meas.pow_const s).mul (hp0_meas.pow_const (1 - s)))
      _ = affinity P0 P1 s ^ n := by
          simp [affinity, μ]
  refine ⟨h_part_a, ?_⟩
  unfold chernoffExponent
  refine le_iInf₂ fun s hs => ?_
  have h_le_one : testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) ≤ 1 := by
    rw [h_errSum]
    calc ∫⁻ ω, min (∏ j, dens0 P0 P1 (ω j)) (∏ j, dens1 P0 P1 (ω j)) ∂(prodMeasure μ n)
        ≤ ∫⁻ ω, ∏ j, dens0 P0 P1 (ω j) ∂(prodMeasure μ n) :=
          lintegral_mono fun ω => min_le_left _ _
      _ = (prodMeasure P0 n) Set.univ := by
          rw [hP0n_wd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := measure_univ
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hA0 : affinity P0 P1 0 = 1 := by
      unfold affinity
      simp only [ENNReal.rpow_zero, one_mul, sub_zero, ENNReal.rpow_one]
      have : ∫⁻ ω, dens0 P0 P1 ω ∂(P0 + P1) = (μ.withDensity (dens0 P0 P1)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [this, ← hP0_wd, measure_univ]
    rw [hA0]
    exact normLog_pow_le hn (by simpa using h_le_one)
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · have hA1 : affinity P0 P1 1 = 1 := by
      unfold affinity
      simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one]
      have : ∫⁻ ω, dens1 P0 P1 ω ∂(P0 + P1) = (μ.withDensity (dens1 P0 P1)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [this, ← hP1_wd, measure_univ]
    rw [hA1]
    exact normLog_pow_le hn (by simpa using h_le_one)
  exact normLog_pow_le hn (h_part_a s ⟨hs0, hs1⟩)
