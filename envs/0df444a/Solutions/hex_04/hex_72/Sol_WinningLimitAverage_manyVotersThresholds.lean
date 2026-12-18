-- Prove2me | solution 1 for WinningLimitAverage.manyVotersThresholds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:12:50.848486+00:00
-- url     : https://prove2.me/submissions/92f08c9e-c020-4988-ba13-913ea5b31445

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold
import Theorems.hex_4e.hex_a6.Thm_WinningLimitAverage_icProb_eq_scoreProb

namespace WinningLimitAverage
open MeasureTheory Filter Topology

instance isProbabilityMeasure_unifIcc : IsProbabilityMeasure unifIcc := by
  constructor; simp [unifIcc]

theorem unifIcc_Ioi {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ioi]
  have : Set.Ioi t ∩ Set.Icc 0 1 = Set.Ioc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Ioc]

theorem transpose_measurePreserving (n m : ℕ) :
    MeasurePreserving (fun s : ScoreMatrix n m => fun a v => s v a) (scoreMeasure n m)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) := by
  have h1 : scoreMeasure n m = (Measure.pi fun _ : Fin n × Fin m => unifIcc).map
      (MeasurableEquiv.curry (Fin n) (Fin m) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin m) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [scoreMeasure, ← this]
  have h2 : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) =
      (Measure.pi fun _ : Fin m × Fin n => unifIcc).map
      (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [← this]
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin n) (Fin m)))
      (Measure.pi fun _ : Fin n × Fin m => unifIcc)
      (Measure.pi fun _ : Fin m × Fin n => unifIcc) :=
    measurePreserving_piCongrLeft (fun _ => unifIcc) (Equiv.prodComm (Fin n) (Fin m))
  refine ⟨by fun_prop, ?_⟩
  rw [h1, h2, Measure.map_map (by fun_prop) (by fun_prop), ← h3.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Independence of the candidates' score columns. -/
theorem scoreMeasure_forall_columns (n m : ℕ) (E : Fin m → Set (Fin n → ℝ))
    (hE : ∀ a, MeasurableSet (E a)) :
    scoreMeasure n m {s | ∀ a, (fun v => s v a) ∈ E a} =
      ∏ a, (Measure.pi fun _ : Fin n => unifIcc) (E a) := by
  have hT := transpose_measurePreserving n m
  have : {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ E a} =
      (fun s : ScoreMatrix n m => fun a v => s v a) ⁻¹' (Set.univ.pi E) := by
    ext s; simp
  rw [this, hT.measure_preimage (MeasurableSet.univ_pi hE).nullMeasurableSet, Measure.pi_pi]

theorem measurableSet_of_lt_pattern {n : ℕ} (β : Fin n → ℝ) (Φ : (Fin n → Bool) → Prop) :
    MeasurableSet {x : Fin n → ℝ | Φ (fun v => decide (β v < x v))} := by
  have hf : Measurable (fun x : Fin n → ℝ => fun v => decide (β v < x v)) := by
    rw [measurable_pi_iff]
    intro v
    apply measurable_to_bool
    have h := measurableSet_lt (measurable_const (a := β v))
      (measurable_pi_apply (X := fun _ : Fin n => ℝ) v)
    convert h using 1
    ext x; simp
  exact hf (Set.to_countable _).measurableSet

theorem measurableSet_card_lt {n : ℕ} (β : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} := by
  have h := measurableSet_of_lt_pattern β
    (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
  have he : {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} =
      {x : Fin n → ℝ | (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
        (fun v => decide (β v < x v))} := by
    ext x; simp
  rw [he]; exact h

/-- `(∏ u)^{(n-1)/n} ≤ ∏_{v ≠ v₀} u_v` when `u_{v₀}` is the minimum of the nonnegative `u`. -/
theorem rpow_prod_le_prod_erase_min {n : ℕ} (u : Fin n → ℝ) (hu0 : ∀ v, 0 ≤ u v)
    (v0 : Fin n) (hv0 : ∀ v, u v0 ≤ u v) :
    (∏ v, u v) ^ (((n : ℝ) - 1) / n) ≤ ∏ v ∈ Finset.univ.erase v0, u v := by
  have hn : 0 < n := Fin.pos v0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ v, u v with hP
  set Q := ∏ v ∈ Finset.univ.erase v0, u v with hQ
  have hPQ : P = u v0 * Q := (Finset.mul_prod_erase _ _ (Finset.mem_univ v0)).symm
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun v _ => hu0 v
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun v _ => hu0 v
  rcases hP0.lt_or_eq with hPpos | hPzero
  · have hu0pos : 0 < u v0 := by
      rcases (hu0 v0).lt_or_eq with h | h
      · exact h
      · rw [hPQ, ← h, zero_mul] at hPpos; exact absurd hPpos (lt_irrefl 0)
    have hpow : u v0 ^ n ≤ P := by
      have : ∏ _v : Fin n, u v0 ≤ P :=
        Finset.prod_le_prod (fun v _ => hu0 v0) (fun v _ => hv0 v)
      simpa [Finset.prod_const] using this
    have hroot : u v0 ≤ P ^ ((1 : ℝ) / n) := by
      have h1 : u v0 = (u v0 ^ n) ^ ((1 : ℝ) / n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0pos.le]
        field_simp
        simp
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
    have hexp : ((n : ℝ) - 1) / n = 1 - 1 / n := by field_simp
    rw [hexp, Real.rpow_sub hPpos, Real.rpow_one]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hPpos _)]
    calc P = u v0 * Q := hPQ
      _ = Q * u v0 := mul_comm _ _
      _ ≤ Q * P ^ ((1 : ℝ) / n) := mul_le_mul_of_nonneg_left hroot hQ0
  · rw [← hPzero]
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · rw [Real.zero_rpow]
      · exact hQ0
      · have : (1 : ℝ) < n := by exact_mod_cast h2
        exact (div_pos (by linarith) hnR).ne'
    · have : n = 1 := by omega
      subst this
      have : Finset.univ.erase v0 = (∅ : Finset (Fin 1)) := by
        ext v; simp [Fin.fin_one_eq_zero v, Fin.fin_one_eq_zero v0]
      simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero]
      rw [hQ, this, Finset.prod_empty]

/-- `0 ≤ 2 ln m / m ≤ 1`. -/
theorem dsBase_nonneg (m : ℕ) : 0 ≤ dsBase m := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    have := Real.log_nonneg this
    positivity

theorem two_log_le (m : ℕ) : 2 * Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hm.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]

theorem dsBase_le_one (m : ℕ) : dsBase m ≤ 1 := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have hm : (0 : ℝ) < m := by exact_mod_cast h
    rw [div_le_one hm]; exact two_log_le m

theorem one_sub_dsBase_pow_le (m : ℕ) (hm : 0 < m) :
    (1 - dsBase m) ^ m ≤ 1 / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.one_sub_div_pow_le_exp_neg (n := m) (t := 2 * Real.log m) (two_log_le m)
  unfold dsBase
  refine this.trans (le_of_eq ?_)
  rw [Real.exp_neg, show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]

theorem dsLevel_mem (n m p : ℕ) : 0 ≤ dsLevel n m p ∧ dsLevel n m p ≤ 1 := by
  unfold dsLevel
  have h0 := dsBase_nonneg m
  have h1 := dsBase_le_one m
  have he : 0 ≤ ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2) := by positivity
  constructor
  · have := Real.rpow_le_one h0 h1 he; linarith
  · have := Real.rpow_nonneg h0 (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2))
    linarith

theorem unifIcc_Ici {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ici t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici t ∩ Set.Icc 0 1 = Set.Icc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

instance isProbabilityMeasure_scoreMeasure (n m : ℕ) : IsProbabilityMeasure (scoreMeasure n m) := by
  unfold scoreMeasure; infer_instance

theorem scoreProb_le_one (n m : ℕ) (A : Set (ScoreMatrix n m)) : scoreProb n m A ≤ 1 := by
  unfold scoreProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem scoreProb_nonneg (n m : ℕ) (A : Set (ScoreMatrix n m)) : 0 ≤ scoreProb n m A :=
  ENNReal.toReal_nonneg

/-- `Pr[A] ≥ 1 − Pr[Aᶜ]` for an arbitrary (not necessarily measurable) set. -/
theorem one_sub_compl_le_scoreProb (n m : ℕ) (A : Set (ScoreMatrix n m)) :
    1 - (scoreMeasure n m Aᶜ).toReal ≤ scoreProb n m A := by
  set μ := scoreMeasure n m
  have hsum : (1 : ENNReal) ≤ μ A + μ Aᶜ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have h1 : 1 ≤ (μ A).toReal + (μ Aᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  unfold scoreProb; linarith

/-- Squeeze: if `Pr[Aᶜ] ≤ b m` eventually and `b m → 0`, then `Pr[A] → 1`. -/
theorem tendsto_scoreProb_one_of_compl_le {n : ℕ} (A : ∀ m, Set (ScoreMatrix n m)) (b : ℕ → ℝ)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hle : ∀ᶠ m in Filter.atTop, (scoreMeasure n m (A m)ᶜ).toReal ≤ b m) :
    Filter.Tendsto (fun m => scoreProb n m (A m)) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun m => 1 - b m) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hle] with m hm
    linarith [one_sub_compl_le_scoreProb n m (A m)]
  · filter_upwards with m using scoreProb_le_one n m (A m)

theorem integrableOn_one_sub_rpow {θ : ℝ} (hθ1 : θ < 1) :
    IntegrableOn (fun y : ℝ => (1 - y) ^ (-θ)) (Set.Icc 0 1) := by
  have h : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-θ)) volume 0 1 := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -θ) (by linarith)
    have := h0.comp_sub_left 1
    simpa using this.symm
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
  exact h

theorem integral_one_sub_rpow {θ : ℝ} (hθ1 : θ < 1) :
    ∫ y, (1 - y) ^ (-θ) ∂unifIcc = 1 / (1 - θ) := by
  rw [unifIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun y => y ^ (-θ)) 1]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith))]
  have : -θ + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow this, show -θ + 1 = 1 - θ by ring]
  simp

/-- Tail bound for a product of independent uniforms: `Pr[∏ (1 - x_v) ≤ t] ≤ t^θ (1-θ)^{-n}`. -/
theorem prod_uniform_tail_le (n : ℕ) {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => unifIcc).real {x | ∏ v, (1 - x v) ≤ t} ≤
      t ^ θ * (1 / (1 - θ)) ^ n := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  set F : (Fin n → ℝ) → ℝ := fun x => ∏ v, (1 - x v) ^ (-θ)
  have hint : Integrable F ν := by
    apply Integrable.fintype_prod (f := fun _ y => (1 - y) ^ (-θ))
    intro i
    exact integrableOn_one_sub_rpow hθ1
  have hIF : ∫ x, F x ∂ν = (1 / (1 - θ)) ^ n := by
    simp only [F, ν]
    rw [integral_fintype_prod_eq_pow (fun y : ℝ => (1 - y) ^ (-θ)), integral_one_sub_rpow hθ1,
      Fintype.card_fin]
  have hae : ∀ᵐ x ∂ν, ∀ v, x v ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro v
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => unifIcc) v
    have h1 : ∀ᵐ y ∂unifIcc, y ∈ Set.Ico (0 : ℝ) 1 := by
      have hIcc : ∀ᵐ y ∂unifIcc, y ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have hne : ∀ᵐ y ∂unifIcc, y ≠ 1 := by
        rw [ae_iff]
        simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
        rw [unifIcc, Measure.restrict_apply (measurableSet_singleton 1)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [hIcc, hne] with y hy hy1
      exact ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
    exact hmp.quasiMeasurePreserving.ae h1
  have hF0 : 0 ≤ᵐ[ν] F := by
    filter_upwards [hae] with x hx
    exact Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by linarith [(hx v).2]) _
  have hmk := mul_meas_ge_le_integral_of_nonneg hF0 hint (t ^ (-θ))
  rw [hIF] at hmk
  have hsub : {x | ∏ v, (1 - x v) ≤ t} ≤ᵐ[ν] {x | t ^ (-θ) ≤ F x} := by
    filter_upwards [hae] with x hx
    show ∏ v, (1 - x v) ≤ t → t ^ (-θ) ≤ F x
    intro hxt
    have hpos : 0 < ∏ v, (1 - x v) := Finset.prod_pos fun v _ => by linarith [(hx v).2]
    have := Real.rpow_le_rpow_of_nonpos hpos hxt (by linarith : -θ ≤ 0)
    simp only [F]
    rw [← Real.finset_prod_rpow _ _ (fun v _ => by linarith [(hx v).2])] at this
    exact this
  have hmono : ν.real {x | ∏ v, (1 - x v) ≤ t} ≤ ν.real {x | t ^ (-θ) ≤ F x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have htθ : 0 < t ^ (-θ) := Real.rpow_pos_of_pos ht _
  have : ν.real {x | t ^ (-θ) ≤ F x} ≤ t ^ θ * (1 / (1 - θ)) ^ n := by
    have h2 : t ^ (-θ) = (t ^ θ)⁻¹ := Real.rpow_neg ht.le θ
    rw [h2] at hmk ⊢
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht θ)).1 hmk
  linarith

/-- `m · (c ln m / m)^{1+δ} → 0`. -/
theorem tendsto_mul_log_div_rpow (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => (m : ℝ) * (c * Real.log m / m) ^ (1 + δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (1 + δ) / x ^ δ) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_rpow_atTop (1 + δ) hδ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun m : ℕ => c ^ (1 + δ) * (Real.log m ^ (1 + δ) / (m : ℝ) ^ δ)) atTop
      (𝓝 (c ^ (1 + δ) * 0)) :=
    (h1.comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm'
  rw [Real.div_rpow (by positivity) hm0.le, Real.mul_rpow hc hlog, Real.rpow_add hm0,
    Real.rpow_one]
  field_simp

theorem scoreMeasure_column (n m : ℕ) (a : Fin m) (E : Set (Fin n → ℝ)) (hE : MeasurableSet E) :
    scoreMeasure n m {s | (fun v => s v a) ∈ E} = (Measure.pi fun _ : Fin n => unifIcc) E := by
  have h := scoreMeasure_forall_columns n m (fun b => if b = a then E else Set.univ)
    (fun b => by split_ifs <;> simp [hE])
  have hs : {s : ScoreMatrix n m | (fun v => s v a) ∈ E} =
      {s | ∀ b, (fun v => s v b) ∈ (if b = a then E else Set.univ)} := by
    ext s; simp only [Set.mem_setOf_eq]; constructor
    · intro h b; split_ifs with hb
      · subst hb; exact h
      · trivial
    · intro h; simpa using h a
  rw [hs, h]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem ae_scoreMeasure_mem_Icc (n m : ℕ) :
    ∀ᵐ s ∂(scoreMeasure n m), ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro v
  have hv := measurePreserving_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin m => unifIcc) v
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), ∀ a, x a ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro a
    have ha := measurePreserving_eval (μ := fun _ : Fin m => unifIcc) a
    exact ha.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  exact hv.quasiMeasurePreserving.ae h2


theorem dsBase_pos {m : ℕ} (hm : 2 ≤ m) : 0 < dsBase m := by
  unfold dsBase
  have : (1 : ℝ) < m := by exact_mod_cast hm
  have := Real.log_pos this
  positivity

theorem dsBase_lt_one {m : ℕ} (hm : 2 ≤ m) : dsBase m < 1 := by
  unfold dsBase
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [div_lt_one hm0]
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hs1 : Real.sqrt m ≠ 1 := by
    intro h
    have := Real.sq_sqrt hm0.le
    rw [h] at this; linarith
  have h1 : Real.log (Real.sqrt m) < Real.sqrt m - 1 := Real.log_lt_sub_one_of_pos hs hs1
  rw [Real.log_sqrt hm0.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]


theorem measurableSet_preimage_bool {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (f : X → ι → Bool) (hf : ∀ i, MeasurableSet {x | f x i = true}) (S : Set (ι → Bool)) :
    MeasurableSet (f ⁻¹' S) := by
  have : Measurable f := by
    rw [measurable_pi_iff]; intro i
    exact measurable_to_bool (hf i)
  exact this (Set.to_countable _).measurableSet

theorem DS_countable (n m : ℕ) : (DS n m).Countable := by
  have : DS n m ⊆ Set.range (fun p : Fin n → Fin (n ^ 2 + 1) => fun v => dsLevel n m (p v)) := by
    intro β hβ
    choose p hp1 hp2 hpv using hβ
    exact ⟨fun v => ⟨p v, by have := hp2 v; omega⟩, funext fun v => (hpv v).symm⟩
  exact (Set.countable_range _).mono this

theorem measurableSet_eventAD (n m : ℕ) : MeasurableSet (eventAD n m) := by
  have : eventAD n m = ⋂ a : Fin m, ⋃ β ∈ {β ∈ DS n m |
      dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n β},
      {s : ScoreMatrix n m | (Finset.univ.filter fun v => s v a < β v).card = n} := by
    ext s; simp [eventAD, and_assoc]
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.biUnion
    ((DS_countable n m).mono (fun β hβ => hβ.1)) fun β _ => ?_
  have := measurableSet_preimage_bool (fun (s : ScoreMatrix n m) (v : Fin n) => decide (s v a < β v))
    (fun v => by
      simpa using measurableSet_lt ((measurable_pi_apply (X := fun _ : Fin m => ℝ) a).comp
          (measurable_pi_apply (X := fun _ : Fin n => Fin m → ℝ) v))
        measurable_const)
    {c | (Finset.univ.filter fun v => c v = true).card = n}
  simpa using this

theorem measurableSet_eventAR (n m : ℕ) : MeasurableSet (eventAR n m) := by
  have : eventAR n m = ⋂ β ∈ DS n m, ({_s : ScoreMatrix n m | ¬ dsBase m < scoreSummary n β} ∪
      ⋃ a : Fin m, {s : ScoreMatrix n m |
        (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => β v < s v a).card : ℝ)}) := by
    ext s; simp [eventAR, or_iff_not_imp_left]
  rw [this]
  refine MeasurableSet.biInter (DS_countable n m) fun β _ => ?_
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun a => ?_)
  · by_cases h : dsBase m < scoreSummary n β <;> simp [h]
  · have := measurableSet_preimage_bool
      (fun (s : ScoreMatrix n m) (v : Fin n) => decide (β v < s v a))
      (fun v => by
        simpa using measurableSet_lt measurable_const
          ((measurable_pi_apply (X := fun _ : Fin m => ℝ) a).comp
          (measurable_pi_apply (X := fun _ : Fin n => Fin m → ℝ) v)))
      {c | (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => c v = true).card : ℝ)}
    simpa using this

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

theorem card_voterGroup_le (n k : ℕ) (i : Fin k) :
    (voterGroup n k i).card ≤ ⌈(n : ℝ) / k⌉₊ := by
  set A := ⌈(i : ℝ) * n / k⌉₊
  set B := ⌈((i : ℝ) + 1) * n / k⌉₊
  have h1 : (voterGroup n k i).card ≤ (Finset.Ico A B).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
    · intro v hv
      simp only [voterGroup, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
      simpa [A, B] using hv
    · intro a _ b _ h; exact Fin.ext h
  have h2 : B ≤ A + ⌈(n : ℝ) / k⌉₊ := by
    have : ((i : ℝ) + 1) * n / k = (i : ℝ) * n / k + (n : ℝ) / k := by ring
    simp only [B, A, this]
    exact Nat.ceil_add_le _ _
  rw [Nat.card_Ico] at h1
  omega

theorem cyclic_index_eq (k : ℕ) (i j : Fin k) :
    (((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat = ((i - j : Fin k) : ℕ) := by
  have hk : 0 < k := Fin.pos i
  rw [Fin.coe_sub]
  have hj := j.isLt
  have : ((i : ℤ) - (j : ℤ)) = (((i : ℕ) + (k - (j : ℕ)) : ℕ) : ℤ) + (-1) * (k : ℤ) := by
    push_cast [Nat.cast_sub hj.le]; ring
  rw [this, Int.add_mul_emod_self_right, ← Int.natCast_mod, Int.toNat_natCast]
  congr 1; omega

theorem sum_fin_sub (k : ℕ) : ∑ i : Fin k, ((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) =
    (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hs : ∑ i : Fin k, ((i : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) k]
    have := Finset.sum_range_id_mul_two k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    have h' : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub h]; simp
    push_cast at h'
    linarith
  have : ∑ i : Fin k, ((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) =
      ∑ i : Fin k, ((k : ℝ) - 1) - ∑ i : Fin k, ((i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; push_cast; ring
  rw [this, hs]; simp; ring

/-- `∏_{l=1}^k (1 − θ_l)^{⌈n/k⌉} = r/m`. -/
theorem prod_one_sub_theta (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hm : 0 < m) :
    ∏ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^ ⌈(n : ℝ) / k⌉₊ = r / m := by
  set d := ⌈(n : ℝ) / k⌉₊
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < d := by
    have : 0 < (n : ℝ) / k := by positivity
    exact_mod_cast Nat.ceil_pos.2 this
  set L := Real.log r - Real.log m
  have hterm : ∀ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^ d =
      Real.exp (((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) * (2 * L / ((k : ℝ) * ((k : ℝ) - 1)))) := by
    intro i
    simp only [cyclicTheta, sub_sub_cancel]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun i _ => hterm i), ← Real.exp_sum, ← Finset.sum_mul, sum_fin_sub]
  have : (k : ℝ) * ((k : ℝ) - 1) / 2 * (2 * L / ((k : ℝ) * ((k : ℝ) - 1))) = L := by
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    field_simp
  rw [this, Real.exp_sub, Real.exp_log hr, Real.exp_log (by exact_mod_cast hm)]

theorem cyclicTheta_mem (n m k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r) (hrm : r < m) (l : ℕ)
    (hl : l ≤ k) : 0 ≤ cyclicTheta n m k r l ∧ cyclicTheta n m k r l ≤ 1 := by
  unfold cyclicTheta
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlR : (l : ℝ) ≤ k := by exact_mod_cast hl
  have hL : Real.log r - Real.log m ≤ 0 := by
    have := Real.log_lt_log hr hrm; linarith
  have h1 : 0 ≤ ((k : ℝ) - l) / ((k : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have h2 : 2 * (Real.log r - Real.log m) / n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have h3 : 0 ≤ ((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ) := by positivity
  have hneg : ((k : ℝ) - l) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
      (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
  constructor
  · have := Real.exp_le_one_iff.2 hneg; linarith
  · have := Real.exp_pos (((k : ℝ) - l) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
      (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ))); linarith

/-- The column event "candidate `a` can serve as `c_j`". -/
def colGood (n m k : ℕ) (r : ℝ) (j : Fin k) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin k, ∀ v ∈ voterGroup n k i,
    cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ x v}

theorem measurableSet_colGood (n m k : ℕ) (r : ℝ) (j : Fin k) :
    MeasurableSet (colGood n m k r j) := by
  have : colGood n m k r j = ⋂ i : Fin k, ⋂ v ∈ voterGroup n k i,
      {x : Fin n → ℝ | cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ x v} := by
    ext x; simp [colGood]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.biInter (Finset.countable_toSet _) fun v _ => ?_
  exact measurableSet_le measurable_const (measurable_pi_apply v)

theorem colGood_prob_ge (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrm : r < m) (j : Fin k) :
    ENNReal.ofReal (r / m) ≤ (Measure.pi fun _ : Fin n => unifIcc) (colGood n m k r j) := by
  have hm : 0 < m := by
    have : (0 : ℝ) < m := hr.trans hrm
    exact_mod_cast this
  have : NeZero k := ⟨by omega⟩
  set θ : Fin k → ℝ := fun i => cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1)
  have hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := by
    intro i
    apply cyclicTheta_mem n m k hk r hr hrm
    rw [cyclic_index_eq]; have := (i - j).isLt; omega
  set t : Fin n → ℝ := fun v => 1 - ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i),
    (1 - θ i)
  have hprod01 : ∀ v, 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i) ∧
      ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i) ≤ 1 := by
    intro v
    exact ⟨Finset.prod_nonneg fun i _ => by linarith [(hθ i).2],
      Finset.prod_le_one (fun i _ => by linarith [(hθ i).2]) (fun i _ => by linarith [(hθ i).1])⟩
  set Bx := Set.univ.pi fun v => Set.Ici (t v)
  have hsub : Bx ⊆ colGood n m k r j := by
    intro x hx i v hv
    simp only [Bx, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies] at hx
    have hle : ∏ i' ∈ Finset.univ.filter (fun i' => v ∈ voterGroup n k i'), (1 - θ i') ≤
        1 - θ i := by
      have hi : i ∈ Finset.univ.filter (fun i' => v ∈ voterGroup n k i') := by simp [hv]
      rw [← Finset.mul_prod_erase _ _ hi]
      have : ∏ i' ∈ (Finset.univ.filter (fun i' => v ∈ voterGroup n k i')).erase i,
          (1 - θ i') ≤ 1 :=
        Finset.prod_le_one (fun i _ => by linarith [(hθ i).2]) (fun i _ => by linarith [(hθ i).1])
      have h0 : 0 ≤ 1 - θ i := by linarith [(hθ i).2]
      nlinarith
    have := hx v
    show θ i ≤ x v
    simp only [t] at this
    linarith
  have hBx : (Measure.pi fun _ : Fin n => unifIcc) Bx =
      ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ (voterGroup n k i).card) := by
    rw [Measure.pi_pi]
    have : ∀ v, unifIcc (Set.Ici (t v)) =
        ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i)) := by
      intro v
      rw [unifIcc_Ici (by simp only [t]; linarith [(hprod01 v).2])]
      simp [t]
    simp_rw [this]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (hprod01 v).1)]
    congr 1
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun i => voterGroup n k i)]
    · simp [Finset.prod_const]
    · intro v i; simp
  calc ENNReal.ofReal (r / m)
      = ENNReal.ofReal (∏ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^
          ⌈(n : ℝ) / k⌉₊) := by rw [prod_one_sub_theta n m k hn hk r hr hm]
    _ = ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ ⌈(n : ℝ) / k⌉₊) := by
        congr 1
        refine (Fintype.prod_equiv (Equiv.addRight j) _ _ ?_)
        intro i
        simp only [θ, Equiv.coe_addRight, cyclic_index_eq, add_sub_cancel_right]
    _ ≤ ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ (voterGroup n k i).card) := by
        apply ENNReal.ofReal_le_ofReal
        apply Finset.prod_le_prod
        · intro i _; exact pow_nonneg (by linarith [(hθ i).2]) _
        · intro i _
          exact pow_le_pow_of_le_one (by linarith [(hθ i).2]) (by linarith [(hθ i).1])
            (card_voterGroup_le n k i)
    _ = _ := hBx.symm
    _ ≤ _ := measure_mono hsub

theorem cyclic_compl_le (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrm : r < m) :
    (scoreMeasure n m {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ).toReal
      ≤ k * Real.exp (-r) := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  have hsub : {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ ⊆
      ⋃ j : Fin k, {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} := by
    intro s hs
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, Set.mem_compl_iff, not_forall,
      not_not] at hcon
    choose c hc using hcon
    exact hs ⟨c, fun i j v hv => hc j i v hv⟩
  have hj : ∀ j : Fin k, scoreMeasure n m {s : ScoreMatrix n m |
      ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} ≤ ENNReal.ofReal (Real.exp (-r)) := by
    intro j
    rw [scoreMeasure_forall_columns n m (fun _ => (colGood n m k r j)ᶜ)
      (fun _ => (measurableSet_colGood n m k r j).compl), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prob_compl_eq_one_sub (measurableSet_colGood n m k r j)]
    have hg := colGood_prob_ge n m k hn hk r hr hrm j
    have hm : (0 : ℝ) < m := hr.trans hrm
    calc (1 - ν (colGood n m k r j)) ^ m ≤ (1 - ENNReal.ofReal (r / m)) ^ m := by
          gcongr
      _ = ENNReal.ofReal ((1 - r / m) ^ m) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
            ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one hm]; exact hrm.le)]
      _ ≤ ENNReal.ofReal (Real.exp (-r)) :=
          ENNReal.ofReal_le_ofReal (Real.one_sub_div_pow_le_exp_neg hrm.le)
  have : scoreMeasure n m {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ ≤
      k * ENNReal.ofReal (Real.exp (-r)) := by
    calc _ ≤ scoreMeasure n m (⋃ j : Fin k, {s : ScoreMatrix n m |
          ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ}) := measure_mono hsub
      _ ≤ ∑ j : Fin k, scoreMeasure n m {s : ScoreMatrix n m |
          ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin k, ENNReal.ofReal (Real.exp (-r)) := Finset.sum_le_sum fun j _ => hj j
      _ = k * ENNReal.ofReal (Real.exp (-r)) := by simp
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_natCast]
    at h2

theorem cyclicThresholdCommitteeExists_aux (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℕ → ℝ)
    (hr_lt : ∀ m : ℕ, r m < m) (hr : Tendsto r atTop atTop) :
    Tendsto (fun m : ℕ => scoreProb n m
      {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k (r m) s c}) atTop (𝓝 1) := by
  apply tendsto_scoreProb_one_of_compl_le _ (fun m => k * Real.exp (-r m))
  · have : Tendsto (fun m => Real.exp (-r m)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hr
    simpa using this.const_mul (k : ℝ)
  · filter_upwards [hr.eventually_gt_atTop 0] with m hm
    exact cyclic_compl_le n m k hn hk (r m) hm (hr_lt m)

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

/-- Score-model version of "some `k`-committee is `α`-winning". -/
def winningEventScore (α : ℝ) (k n m : ℕ) : Set (ScoreMatrix n m) :=
  {s | ∃ S : Finset (Fin m), S.card = k ∧
    ∀ a, a ∉ S → α * n ≤ ((Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card : ℝ)}

theorem winningProb_eq_score (α : ℝ) (k n m : ℕ) :
    winningProb α k n m = scoreProb n m (winningEventScore α k n m) := by
  apply icProb_eq_scoreProb
  intro s _ P hP
  have h : ∀ S a, committeePrefVoters P S a =
      Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c := by
    intro S a
    unfold committeePrefVoters
    exact Finset.filter_congr fun v _ => by simp only [hP]
  simp only [winningEventScore, Set.mem_setOf_eq, IsAlphaWinning, h]

theorem card_group_le (n D : ℕ) (hD : 0 < D) (i : ℕ) :
    (Finset.univ.filter fun v : Fin n => (v : ℕ) / D = i).card ≤ D := by
  have : (Finset.univ.filter fun v : Fin n => (v : ℕ) / D = i).card ≤
      (Finset.Ico (i * D) (i * D + D)).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_Ico, Set.mem_Ico]
      have h1 := Nat.div_add_mod (v : ℕ) D
      have h2 := Nat.mod_lt (v : ℕ) hD
      rw [hv] at h1
      rw [mul_comm] at h1
      generalize i * D = t at *
      constructor <;> omega
    · intro a _ b _ h; exact Fin.ext h
  simpa using this

/-- box of a voter set `G`: all coordinates in `G` are at least `1 - y` -/
def boxSet {n : ℕ} (G : Finset (Fin n)) (y : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun v => if v ∈ G then Set.Ici (1 - y) else Set.univ

theorem measurableSet_boxSet {n : ℕ} (G : Finset (Fin n)) (y : ℝ) :
    MeasurableSet (boxSet G y) :=
  MeasurableSet.univ_pi fun v => by split_ifs <;> simp [measurableSet_Ici]

theorem mem_boxSet {n : ℕ} (G : Finset (Fin n)) (y : ℝ) (x : Fin n → ℝ) :
    x ∈ boxSet G y ↔ ∀ v ∈ G, 1 - y ≤ x v := by
  simp only [boxSet, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h v hv; have := h v; simpa [hv] using this
  · intro h v; split_ifs with hv
    · exact h v hv
    · trivial

theorem pi_boxSet {n : ℕ} (G : Finset (Fin n)) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Measure.pi fun _ : Fin n => unifIcc) (boxSet G y) = ENNReal.ofReal (y ^ G.card) := by
  rw [boxSet, Measure.pi_pi]
  have : ∀ v, unifIcc (if v ∈ G then Set.Ici (1 - y) else Set.univ) =
      if v ∈ G then ENNReal.ofReal y else 1 := by
    intro v; split_ifs
    · rw [unifIcc_Ici (by linarith)]; congr 1; ring
    · simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ENNReal.ofReal_pow hy0]

/-- union of boxes over all `L`-subsets -/
def highSet (n L : ℕ) (y : ℝ) : Set (Fin n → ℝ) :=
  ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard L, boxSet T y

theorem measurableSet_highSet (n L : ℕ) (y : ℝ) : MeasurableSet (highSet n L y) :=
  Finset.measurableSet_biUnion _ fun T _ => measurableSet_boxSet T y

theorem mem_highSet_of_card {n L : ℕ} {y : ℝ} (x : Fin n → ℝ)
    (hx : L ≤ (Finset.univ.filter fun v => 1 - y ≤ x v).card) : x ∈ highSet n L y := by
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hx
  simp only [highSet, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop]
  refine ⟨T, ⟨Finset.subset_univ _, hTc⟩, ?_⟩
  rw [mem_boxSet]
  intro v hv
  have := hT hv; simpa using this

theorem pi_highSet_le (n L : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Measure.pi fun _ : Fin n => unifIcc) (highSet n L y) ≤
      (n.choose L : ENNReal) * ENNReal.ofReal (y ^ L) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hbox : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard L,
      (Measure.pi fun _ : Fin n => unifIcc) (boxSet T y) = ENNReal.ofReal (y ^ L) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [pi_boxSet T hy0 hy1, hT.2]
  rw [Finset.sum_congr rfl hbox, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]


theorem winningScore_compl_le (α : ℝ) (k n m L : ℕ) (hk : 0 < k) (hn : 0 < n) (hkm : k ≤ m)
    (hαL : α * n ≤ (n : ℝ) + 1 - L) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    scoreMeasure n m (winningEventScore α k n m)ᶜ ≤
      k * (1 - ENNReal.ofReal (y ^ ⌈(n : ℝ) / k⌉₊)) ^ m +
        m * ((n.choose L : ENNReal) * ENNReal.ofReal (y ^ L)) := by
  set D := ⌈(n : ℝ) / k⌉₊ with hDdef
  set ν := Measure.pi fun _ : Fin n => unifIcc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : 0 < D := Nat.ceil_pos.2 (by positivity)
  have hnD : n ≤ k * D := by
    have h1 : (n : ℝ) / k ≤ D := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ k * D := by rwa [div_le_iff₀ hkR, mul_comm] at h1
    exact_mod_cast h2
  have hgrp : ∀ v : Fin n, (v : ℕ) / D < k := by
    intro v
    rw [Nat.div_lt_iff_lt_mul hD]
    exact lt_of_lt_of_le v.isLt hnD
  set grp : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun v => (v : ℕ) / D = i
  set Fail : Fin k → Set (ScoreMatrix n m) :=
    fun i => {s | ∀ a, (fun v => s v a) ∈ (boxSet (grp i) y)ᶜ}
  set High : Fin m → Set (ScoreMatrix n m) :=
    fun a => {s | (fun v => s v a) ∈ highSet n L y}
  have hsub : (winningEventScore α k n m)ᶜ ⊆ (⋃ i, Fail i) ∪ ⋃ a, High a := by
    intro s hs
    by_contra hc
    apply hs
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hc
    obtain ⟨hF, hH⟩ := hc
    have hF' : ∀ i, ∃ a, (fun v => s v a) ∈ boxSet (grp i) y := by
      intro i; by_contra h; push_neg at h; exact hF i h
    choose c hc using hF'
    have hS0 : (Finset.univ.image c).card ≤ k := by
      refine (Finset.card_image_le).trans ?_; simp
    obtain ⟨S, hS0S, hSc⟩ := Finset.exists_superset_card_eq hS0 (by simpa using hkm)
    refine ⟨S, hSc, fun a _ => ?_⟩
    have hlow : (Finset.univ.filter fun v => 1 - y ≤ s v a).card < L := by
      by_contra h; push_neg at h
      exact hH a (mem_highSet_of_card _ h)
    have hsub2 : (Finset.univ.filter fun v => s v a < 1 - y) ⊆
        Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨c ⟨(v : ℕ) / D, hgrp v⟩, hS0S (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      have := (mem_boxSet _ _ _).1 (hc ⟨(v : ℕ) / D, hgrp v⟩) v (by simp [grp])
      linarith
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v => s v a < 1 - y)
    have e : (Finset.univ.filter fun v => ¬ s v a < 1 - y) =
        Finset.univ.filter fun v => 1 - y ≤ s v a := by
      ext v; simp
    rw [e, Finset.card_univ, Fintype.card_fin] at hsplit
    have hcard := Finset.card_le_card hsub2
    have h3 : (n : ℝ) + 1 - L ≤
        ((Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card : ℝ) := by
      have : n + 1 ≤ L + (Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card := by omega
      have : ((n + 1 : ℕ) : ℝ) ≤ ((L + (Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card
        : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    linarith
  have hFail : ∀ i, scoreMeasure n m (Fail i) ≤ (1 - ENNReal.ofReal (y ^ D)) ^ m := by
    intro i
    simp only [Fail]
    rw [scoreMeasure_forall_columns n m (fun _ => (boxSet (grp i) y)ᶜ)
      (fun _ => (measurableSet_boxSet _ _).compl), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prob_compl_eq_one_sub (measurableSet_boxSet _ _), pi_boxSet _ hy0 hy1]
    refine pow_le_pow_left₀ bot_le (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hy0 hy1 (card_group_le n D hD i))) _) m
  have hHigh : ∀ a, scoreMeasure n m (High a) ≤
      (n.choose L : ENNReal) * ENNReal.ofReal (y ^ L) := by
    intro a
    simp only [High]
    rw [scoreMeasure_column n m a _ (measurableSet_highSet n L y)]
    exact pi_highSet_le n L hy0 hy1
  calc scoreMeasure n m (winningEventScore α k n m)ᶜ
      ≤ scoreMeasure n m ((⋃ i, Fail i) ∪ ⋃ a, High a) := measure_mono hsub
    _ ≤ scoreMeasure n m (⋃ i, Fail i) + scoreMeasure n m (⋃ a, High a) := measure_union_le _ _
    _ ≤ (∑ i, scoreMeasure n m (Fail i)) + ∑ a, scoreMeasure n m (High a) :=
        add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (∑ _i : Fin k, (1 - ENNReal.ofReal (y ^ D)) ^ m) +
          ∑ _a : Fin m, (n.choose L : ENNReal) * ENNReal.ofReal (y ^ L) :=
        add_le_add (Finset.sum_le_sum fun i _ => hFail i) (Finset.sum_le_sum fun a _ => hHigh a)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]


theorem winningScore_tendsto_one (α : ℝ) (k n L : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hαL : α * n ≤ (n : ℝ) + 1 - L) (hDL : ⌈(n : ℝ) / k⌉₊ + 1 ≤ L) :
    Tendsto (fun m => winningProb α k n m) atTop (𝓝 1) := by
  set D := ⌈(n : ℝ) / k⌉₊ with hDdef
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : 0 < D := Nat.ceil_pos.2 (by positivity)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  simp_rw [winningProb_eq_score]
  set b : ℕ → ℝ := fun m => k * (1 / (m : ℝ) ^ 2) +
    (n.choose L : ℝ) * ((m : ℝ) * (2 * Real.log m / m) ^ (1 + 1 / (D : ℝ)))
  refine tendsto_scoreProb_one_of_compl_le _ b ?_ ?_
  · have h1 : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa [one_div_pow] using this
    have h2 := tendsto_mul_log_div_rpow 2 (1 / (D : ℝ)) (by norm_num) (by positivity)
    have := (h1.const_mul (k : ℝ)).add (h2.const_mul (n.choose L : ℝ))
    simpa [b] using this
  · filter_upwards [eventually_ge_atTop (max k 2)] with m hm
    have hkm : k ≤ m := le_of_max_le_left hm
    have hm2 : 2 ≤ m := le_of_max_le_right hm
    set x := dsBase m
    have hx0 : 0 < x := dsBase_pos hm2
    have hx1 : x ≤ 1 := dsBase_le_one m
    set y := x ^ (1 / (D : ℝ))
    have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
    have hy1 : y ≤ 1 := Real.rpow_le_one hx0.le hx1 (by positivity)
    have hyD : y ^ D = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_cancel hDR.ne', Real.rpow_one]
    have hyL : y ^ L ≤ x ^ (1 + 1 / (D : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
      have : ((D : ℝ) + 1) ≤ L := by exact_mod_cast hDL
      rw [one_add_div hDR.ne', div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right this hDR.le
    have hmain := winningScore_compl_le α k n m L hk hn hkm hαL hy0 hy1
    rw [← hDdef, hyD] at hmain
    have hmR : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hfirst : (1 - ENNReal.ofReal x) ^ m = ENNReal.ofReal ((1 - x) ^ m) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0.le,
        ENNReal.ofReal_pow (by linarith)]
    have hb0 : 0 ≤ b m := by simp only [b]; positivity
    apply ENNReal.toReal_le_of_le_ofReal hb0
    refine hmain.trans ?_
    simp only [b]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), hfirst]
    gcongr
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      gcongr
      exact one_sub_dsBase_pow_le m (by omega)
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_left_comm]
      gcongr
      exact hyL
end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

/-- Score-model version of "some `k`-committee is `α`-dominating". -/
def domEventScore (α : ℝ) (k n m : ℕ) : Set (ScoreMatrix n m) :=
  {s | ∃ S : Finset (Fin m), S.card = k ∧ ∀ a, a ∉ S → ∃ b ∈ S,
    α * n ≤ ((Finset.univ.filter fun v => s v a < s v b).card : ℝ)}

theorem dominatingProb_eq_score (α : ℝ) (k n m : ℕ) :
    dominatingProb α k n m = scoreProb n m (domEventScore α k n m) := by
  apply icProb_eq_scoreProb
  intro s _ P hP
  have h : ∀ b a, prefVoters P b a = Finset.univ.filter fun v => s v a < s v b := by
    intro b a
    unfold prefVoters
    exact Finset.filter_congr fun v _ => by simp only [hP]
  simp only [domEventScore, Set.mem_setOf_eq, IsAlphaDominating, h]

theorem exists_voterGroup (n k : ℕ) (hk : 0 < k) (v : Fin n) : ∃ i : Fin k, v ∈ voterGroup n k i := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hex : ∃ i : ℕ, (v : ℕ) < ⌈((i : ℝ) + 1) * n / k⌉₊ := by
    refine ⟨k - 1, ?_⟩
    have : (((k - 1 : ℕ) : ℝ) + 1) * n / k = n := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [this, Nat.ceil_natCast]; exact v.isLt
  classical
  set i0 := Nat.find hex
  have hi0 : (v : ℕ) < ⌈((i0 : ℝ) + 1) * n / k⌉₊ := Nat.find_spec hex
  have hi0k : i0 < k := by
    have : i0 ≤ k - 1 := Nat.find_min' hex (by
      have : (((k - 1 : ℕ) : ℝ) + 1) * n / k = n := by
        rw [Nat.cast_sub (by omega)]; field_simp; ring
      rw [this, Nat.ceil_natCast]; exact v.isLt)
    omega
  refine ⟨⟨i0, hi0k⟩, ?_⟩
  simp only [voterGroup, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, hi0⟩
  rcases Nat.eq_zero_or_pos i0 with h0 | hpos
  · simp [h0]
  · obtain ⟨j, hj⟩ : ∃ j, i0 = j + 1 := ⟨i0 - 1, by omega⟩
    have hmin := Nat.find_min hex (show j < i0 by omega)
    push_neg at hmin
    have e : ((i0 : ℝ)) * n / k = ((j : ℝ) + 1) * n / k := by rw [hj]; push_cast; ring
    rw [e]; exact hmin

/-- the number of thresholds `θ_{t+1}`, `t ∈ [k]`, strictly above `x_v`, summed over voters -/
noncomputable def cntCol (n m k : ℕ) (r : ℝ) (x : Fin n → ℝ) : ℕ :=
  ∑ v, (Finset.univ.filter fun t : Fin k => x v < cyclicTheta n m k r ((t : ℕ) + 1)).card

theorem exists_dominator {n m k : ℕ} (hk : 0 < k) (r α : ℝ) (s : ScoreMatrix n m)
    (c : Fin k → Fin m) (hc : IsCyclicThresholdCommittee n m k r s c) (a : Fin m)
    (hcnt : (k : ℝ) * (α * n) ≤ cntCol n m k r (fun v => s v a)) :
    ∃ j, α * n ≤ ((Finset.univ.filter fun v => s v a < s v (c j)).card : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  by_contra h
  push_neg at h
  have hsum : (∑ j : Fin k, ((Finset.univ.filter fun v => s v a < s v (c j)).card : ℝ)) <
      ∑ _j : Fin k, α * n := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : cntCol n m k r (fun v => s v a) ≤
      ∑ j : Fin k, (Finset.univ.filter fun v => s v a < s v (c j)).card := by
    have hswap : ∑ j : Fin k, (Finset.univ.filter fun v => s v a < s v (c j)).card =
        ∑ v : Fin n, (Finset.univ.filter fun j : Fin k => s v a < s v (c j)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    unfold cntCol
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨i, hi⟩ := exists_voterGroup n k hk v
    have hcard : (Finset.univ.filter fun t : Fin k => s v a < cyclicTheta n m k r ((t : ℕ) + 1)).card
        = (Finset.univ.filter fun j : Fin k =>
            s v a < cyclicTheta n m k r (((i - j : Fin k) : ℕ) + 1)).card := by
      apply Finset.card_nbij' (fun t => i - t) (fun j => i - j)
      · intro t ht; simpa using ht
      · intro j hj; simpa using hj
      · intro t _; simp
      · intro j _; simp
    rw [hcard]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := hc i j v hi
    rw [cyclic_index_eq] at this
    linarith
  have : ((cntCol n m k r (fun v => s v a) : ℕ) : ℝ) ≤
      ∑ j : Fin k, ((Finset.univ.filter fun v => s v a < s v (c j)).card : ℝ) := by
    exact_mod_cast hle
  linarith


theorem cyclicTheta_last (n m k : ℕ) (r : ℝ) : cyclicTheta n m k r k = 0 := by
  simp [cyclicTheta]

/-- the common factor `c = 2 (ln r − ln m)/n · (n/k)/⌈n/k⌉ ≤ 0` -/
noncomputable def cycC (n m k : ℕ) (r : ℝ) : ℝ :=
  (2 * (Real.log r - Real.log m) / n) * (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ))

theorem one_sub_cyclicTheta (n m k : ℕ) (r : ℝ) (i : ℕ) :
    1 - cyclicTheta n m k r i = Real.exp (((k : ℝ) - i) / ((k : ℝ) - 1) * cycC n m k r) := by
  simp only [cyclicTheta, cycC]; ring_nf

theorem cycC_nonpos (n m k : ℕ) {r : ℝ} (hr : 0 < r) (hrm : r < m) : cycC n m k r ≤ 0 := by
  unfold cycC
  have : Real.log r - Real.log m < 0 := by
    have := Real.log_lt_log hr hrm; linarith
  apply mul_nonpos_of_nonpos_of_nonneg
  · apply div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  · positivity

theorem cyclicTheta_anti (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m)
    {t t' : ℕ} (h : t ≤ t') : cyclicTheta n m k r (t' + 1) ≤ cyclicTheta n m k r (t + 1) := by
  have h1 := one_sub_cyclicTheta n m k r (t + 1)
  have h2 := one_sub_cyclicTheta n m k r (t' + 1)
  have hc := cycC_nonpos n m k hr hrm
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have : ((k : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - 1) * cycC n m k r ≤
      ((k : ℝ) - ((t' + 1 : ℕ) : ℝ)) / ((k : ℝ) - 1) * cycC n m k r := by
    apply mul_le_mul_of_nonpos_right _ hc
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : ((t : ℕ) : ℝ) ≤ t' := by exact_mod_cast h
    push_cast; linarith
  have := Real.exp_le_exp.2 this
  linarith

/-- band index of a score: the number of thresholds above it -/
theorem band_spec (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m) {z : ℝ}
    (hz : 0 ≤ z) :
    (Finset.univ.filter fun t : Fin k => z < cyclicTheta n m k r ((t : ℕ) + 1)).card < k ∧
    cyclicTheta n m k r
      ((Finset.univ.filter fun t : Fin k => z < cyclicTheta n m k r ((t : ℕ) + 1)).card + 1) ≤ z := by
  set F := Finset.univ.filter fun t : Fin k => z < cyclicTheta n m k r ((t : ℕ) + 1)
  have hlast : (⟨k - 1, by omega⟩ : Fin k) ∉ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have : k - 1 + 1 = k := by omega
    simp only [this, cyclicTheta_last]; exact hz
  have hlt : F.card < k := by
    have : F ⊆ Finset.univ.erase ⟨k - 1, by omega⟩ := by
      intro t ht; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact hlast ht
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨hlt, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.Iic (⟨F.card, hlt⟩ : Fin k) ⊆ F := by
    intro t ht
    simp only [Finset.mem_Iic] at ht
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    have := cyclicTheta_anti n m k hk hr hrm (t := (t : ℕ)) (t' := F.card) (by
      rw [Fin.le_def] at ht; simpa using ht)
    linarith
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  simp at this

/-- the box of a band assignment `g` -/
def bandBox (n m k : ℕ) (r : ℝ) (g : Fin n → Fin k) : Set (Fin n → ℝ) :=
  Set.univ.pi fun v => Set.Ici (cyclicTheta n m k r ((g v : ℕ) + 1))

theorem pi_bandBox (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m) (g : Fin n → Fin k) :
    (Measure.pi fun _ : Fin n => unifIcc) (bandBox n m k r g) =
      ENNReal.ofReal (Real.exp (cycC n m k r / ((k : ℝ) - 1) *
        ∑ v, ((k : ℝ) - 1 - (g v : ℝ)))) := by
  rw [bandBox, Measure.pi_pi]
  have hθ : ∀ v, unifIcc (Set.Ici (cyclicTheta n m k r ((g v : ℕ) + 1))) =
      ENNReal.ofReal (Real.exp (cycC n m k r / ((k : ℝ) - 1) * ((k : ℝ) - 1 - (g v : ℝ)))) := by
    intro v
    rw [unifIcc_Ici (cyclicTheta_mem n m k hk r hr hrm _ (by omega)).1, one_sub_cyclicTheta]
    congr 2; push_cast; ring
  simp_rw [hθ]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.mul_sum]

theorem bandBox_le (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m) (α : ℝ)
    (g : Fin n → Fin k) (hg : (∑ v, (g v : ℝ)) < k * (α * n)) :
    (Measure.pi fun _ : Fin n => unifIcc) (bandBox n m k r g) ≤
      ENNReal.ofReal (Real.exp (cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)))) := by
  rw [pi_bandBox n m k hk hr hrm g]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hc : cycC n m k r / ((k : ℝ) - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (cycC_nonpos n m k hr hrm) (by linarith)
  apply mul_le_mul_of_nonpos_left _ hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith


theorem domScore_compl_le (α : ℝ) (k n m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (hrm : r < m) :
    (scoreMeasure n m (domEventScore α k n m)ᶜ).toReal ≤
      k * Real.exp (-r) + m * ((k : ℝ) ^ n *
        Real.exp (cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)))) := by
  classical
  set E := Real.exp (cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)))
  set μ := scoreMeasure n m
  set ν := Measure.pi fun _ : Fin n => unifIcc
  set G := Finset.univ.filter fun g : Fin n → Fin k => (∑ v, (g v : ℝ)) < k * (α * n)
  set U := ⋃ g ∈ G, bandBox n m k r g
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun g _ =>
    MeasurableSet.univ_pi fun v => measurableSet_Ici
  set Cyc := {s : ScoreMatrix n m | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}
  set High : Fin m → Set (ScoreMatrix n m) := fun a => {s | (fun v => s v a) ∈ U}
  set Null := {s : ScoreMatrix n m | ¬ ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1}
  have hsub : (domEventScore α k n m)ᶜ ⊆ Cycᶜ ∪ (⋃ a, High a) ∪ Null := by
    intro s hs
    by_contra hc
    apply hs
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_or, not_not,
      not_exists] at hc
    obtain ⟨⟨⟨c, hcyc⟩, hH⟩, hN⟩ := hc
    have hN' : ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1 := by simpa [Null] using hN
    have hS0 : (Finset.univ.image c).card ≤ k := by
      refine (Finset.card_image_le).trans ?_; simp
    obtain ⟨S, hS0S, hSc⟩ := Finset.exists_superset_card_eq hS0 (by simpa using hkm)
    refine ⟨S, hSc, fun a _ => ?_⟩
    have hcnt : (k : ℝ) * (α * n) ≤ cntCol n m k r (fun v => s v a) := by
      by_contra hlt
      push_neg at hlt
      apply hH a
      have hb := fun v => band_spec n m k hk hr hrm (hN' v a).1
      let g : Fin n → Fin k := fun v => ⟨_, (hb v).1⟩
      have hgG : g ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (∑ v, (g v : ℝ)) = (cntCol n m k r (fun v => s v a) : ℝ) := by
          simp only [cntCol, g]; push_cast; rfl
        rw [this]; exact hlt
      simp only [High, U, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      refine ⟨g, hgG, ?_⟩
      simp only [bandBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ici]
      intro v; exact (hb v).2
    obtain ⟨j, hj⟩ := exists_dominator (by omega) r α s c hcyc a hcnt
    exact ⟨c j, hS0S (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hj⟩
  have hNull : μ Null = 0 := by
    have := ae_scoreMeasure_mem_Icc n m
    rw [ae_iff] at this; exact this
  have hHigh : ∀ a, μ (High a) ≤ (k : ENNReal) ^ n * ENNReal.ofReal E := by
    intro a
    simp only [High]
    rw [scoreMeasure_column n m a U hU]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ g ∈ G, ν (bandBox n m k r g) ≤ ∑ _g ∈ G, ENNReal.ofReal E :=
          Finset.sum_le_sum fun g hg => bandBox_le n m k hk hr hrm α g (by
            simpa [G] using hg)
      _ = G.card * ENNReal.ofReal E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ENNReal) ^ n * ENNReal.ofReal E := by
          gcongr
          have : G.card ≤ k ^ n := by
            refine (Finset.card_filter_le _ _).trans ?_
            simp
          exact_mod_cast this
  have hCyc : μ Cycᶜ ≤ ENNReal.ofReal (k * Real.exp (-r)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Cycᶜ)]
    exact ENNReal.ofReal_le_ofReal (cyclic_compl_le n m k hn hk r hr hrm)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc μ (domEventScore α k n m)ᶜ ≤ μ (Cycᶜ ∪ (⋃ a, High a) ∪ Null) := measure_mono hsub
    _ ≤ μ Cycᶜ + μ (⋃ a, High a) + μ Null := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (k * Real.exp (-r)) + ∑ _a : Fin m, (k : ENNReal) ^ n * ENNReal.ofReal E
        + 0 := by
        rw [hNull]
        gcongr
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ => hHigh a)
    _ = ENNReal.ofReal (k * Real.exp (-r) + m * ((k : ℝ) ^ n * E)) := by
        rw [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem dominating_tendsto_one (α : ℝ) (k n : ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    (hγ : 1 < 2 * (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) * (((k : ℝ) - 1 - k * α) / ((k : ℝ) - 1))) :
    Tendsto (fun m => dominatingProb α k n m) atTop (𝓝 1) := by
  set γ := 2 * (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) * (((k : ℝ) - 1 - k * α) / ((k : ℝ) - 1))
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [dominatingProb_eq_score]
  set b : ℕ → ℝ := fun m => k * Real.exp (-(Real.log m - 1)) +
    (k : ℝ) ^ n * ((m : ℝ) * (1 * Real.log m / m) ^ (1 + (γ - 1)))
  refine tendsto_scoreProb_one_of_compl_le _ b ?_ ?_
  · have hlog : Tendsto (fun m : ℕ => Real.log m - 1) atTop atTop := by
      have := tendsto_atTop_add_const_right _ (-1)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [sub_eq_add_neg] using this
    have h1 : Tendsto (fun m : ℕ => Real.exp (-(Real.log m - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog)
    have h2 := tendsto_mul_log_div_rpow 1 (γ - 1) (by norm_num) (by linarith)
    have := (h1.const_mul (k : ℝ)).add (h2.const_mul ((k : ℝ) ^ n))
    simpa [b] using this
  · filter_upwards [eventually_ge_atTop (max k 3)] with m hm
    have hkm : k ≤ m := le_of_max_le_left hm
    have hm3 : 3 ≤ m := le_of_max_le_right hm
    have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hmR : (0 : ℝ) < m := by linarith
    have hlog1 : 1 < Real.log m := by
      rw [Real.lt_log_iff_exp_lt hmR]
      have := Real.exp_one_lt_d9; linarith
    set r := Real.log m - 1
    have hr : 0 < r := by simp only [r]; linarith
    have hrm : r < m := by
      have := Real.log_le_sub_one_of_pos hmR; simp only [r]; linarith
    have h := domScore_compl_le α k n m hk hkm hn hr hrm
    refine h.trans ?_
    simp only [b]
    apply add_le_add le_rfl
    have hE : cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)) =
        Real.log (r / m) * γ := by
      rw [Real.log_div hr.ne' hmR.ne']
      simp only [cycC, γ]
      field_simp
    rw [hE, ← Real.rpow_def_of_pos (div_pos hr hmR), show (1 : ℝ) + (γ - 1) = γ by ring,
      one_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hmR.le
    apply Real.rpow_le_rpow (div_pos hr hmR).le _ (by linarith)
    apply div_le_div_of_nonneg_right _ hmR.le
    simp only [r]; linarith

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

theorem unifIcc_singleton (y : ℝ) : unifIcc {y} = 0 := by
  rw [unifIcc, Measure.restrict_apply (measurableSet_singleton y)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

theorem pi_unif_eq_null {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (Measure.pi fun _ : Fin m => unifIcc) {x | x a = x b} = 0 := by
  have hmap : (Measure.pi fun _ : Fin m => unifIcc).map (fun x => (x a, x b)) =
      unifIcc.prod unifIcc := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hab
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  have : {x : Fin m → ℝ | x a = x b} = (fun x => (x a, x b)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [this, ← Measure.map_apply (by fun_prop) hdiag, hmap]
  rw [Measure.measure_prod_null hdiag]
  filter_upwards with y
  have : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by
    ext z; simp [eq_comm]
  simp [this, unifIcc_singleton]

theorem ae_injective (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), Function.Injective x := by
  have : ∀ a b : Fin m, ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), a ≠ b → x a ≠ x b := by
    intro a b
    by_cases hab : a = b
    · exact ae_of_all _ fun x h => absurd hab h
    · have := pi_unif_eq_null hab
      rw [ae_iff]
      simpa [hab] using this
  have h2 := ae_all_iff.2 fun a => ae_all_iff.2 (this a)
  filter_upwards [h2] with x hx
  intro a b hxab
  by_contra hne
  exact hx a b hne hxab

theorem measurePreserving_comp_perm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → ℝ => fun a => x (τ a))
      (Measure.pi fun _ : Fin m => unifIcc) (Measure.pi fun _ : Fin m => unifIcc) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => unifIcc) τ.symm
  convert h using 1
  ext x a
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory ProbabilityTheory Filter Topology

/-- `c` is the strict maximum of `x` over `T` -/
def argmaxSet {m : ℕ} (T : Finset (Fin m)) (c : Fin m) : Set (Fin m → ℝ) :=
  {x | ∀ d ∈ T, d ≠ c → x d < x c}

theorem measurableSet_argmaxSet {m : ℕ} (T : Finset (Fin m)) (c : Fin m) :
    MeasurableSet (argmaxSet T c) := by
  have : argmaxSet T c = ⋂ d ∈ T, ⋂ (_ : d ≠ c), {x : Fin m → ℝ | x d < x c} := by
    ext x; simp [argmaxSet]
  rw [this]
  exact Finset.measurableSet_biInter _ fun d _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply d) (measurable_pi_apply c)

theorem argmax_prob_eq {m : ℕ} (T : Finset (Fin m)) {c c' : Fin m} (hc : c ∈ T) (hc' : c' ∈ T) :
    (Measure.pi fun _ : Fin m => unifIcc) (argmaxSet T c) =
      (Measure.pi fun _ : Fin m => unifIcc) (argmaxSet T c') := by
  set τ := Equiv.swap c c'
  have hmp := measurePreserving_comp_perm τ
  have hpre : (fun x : Fin m → ℝ => fun a => x (τ a)) ⁻¹' argmaxSet T c' = argmaxSet T c := by
    ext x
    simp only [Set.mem_preimage, argmaxSet, Set.mem_setOf_eq]
    have hτc' : τ c' = c := Equiv.swap_apply_right c c'
    rw [hτc']
    constructor
    · intro h d hd hdc
      have hτd : τ (τ d) = d := Equiv.swap_apply_self c c' d
      have h1 : τ d ∈ T := by
        simp only [τ, Equiv.swap_apply_def]; split_ifs <;> assumption
      have h2 : τ d ≠ c' := by
        intro h'; apply hdc; rw [← hτd, h']; exact Equiv.swap_apply_right c c'
      have := h (τ d) h1 h2
      rwa [hτd] at this
    · intro h d hd hdc'
      apply h (τ d)
      · simp only [τ, Equiv.swap_apply_def]; split_ifs <;> assumption
      · intro h'
        apply hdc'
        have : τ (τ d) = τ c := by rw [h']
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
  rw [← hpre, hmp.measure_preimage (measurableSet_argmaxSet T c').nullMeasurableSet]

theorem argmax_prob {m : ℕ} (T : Finset (Fin m)) {c : Fin m} (hc : c ∈ T) :
    (Measure.pi fun _ : Fin m => unifIcc) (argmaxSet T c) = (T.card : ENNReal)⁻¹ := by
  set ν := Measure.pi fun _ : Fin m => unifIcc
  have hdisj : (T : Set (Fin m)).PairwiseDisjoint (argmaxSet T) := by
    intro c1 h1 c2 h2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have a := hx1 c2 h2 (Ne.symm hne)
    have b := hx2 c1 h1 hne
    linarith
  have hcover : ∀ᵐ x ∂ν, x ∈ ⋃ c ∈ T, argmaxSet T c := by
    filter_upwards [ae_injective m] with x hx
    obtain ⟨c0, hc0, hmax⟩ := T.exists_max_image x ⟨c, hc⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨c0, hc0, fun d hd hdc => lt_of_le_of_ne (hmax d hd) fun h => hdc (hx h)⟩
  have hsum : ∑ c' ∈ T, ν (argmaxSet T c') = 1 := by
    rw [← measure_biUnion_finset hdisj fun c' _ => measurableSet_argmaxSet T c']
    have hnull : ν (⋃ c ∈ T, argmaxSet T c)ᶜ = 0 := by
      rw [ae_iff] at hcover
      exact hcover
    rw [measure_congr (ae_eq_univ.2 hnull), measure_univ]
  rw [Finset.sum_congr rfl fun c' hc' => argmax_prob_eq T hc' hc, Finset.sum_const,
    nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)


theorem prob_beaten_by_committee {m : ℕ} (S : Finset (Fin m)) (a : Fin m) (ha : a ∉ S) :
    (Measure.pi fun _ : Fin m => unifIcc).real {x | ∃ c ∈ S, x a < x c} =
      (S.card : ℝ) / (S.card + 1) := by
  set ν := Measure.pi fun _ : Fin m => unifIcc
  set T := insert a S
  have hT : T.card = S.card + 1 := Finset.card_insert_of_notMem ha
  have hae : ({x : Fin m → ℝ | ∃ c ∈ S, x a < x c} : Set (Fin m → ℝ)) =ᵐ[ν]
      ((argmaxSet T a)ᶜ : Set (Fin m → ℝ)) := by
    apply Filter.Eventually.set_eq
    filter_upwards [ae_injective m] with x hx
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, argmaxSet, T, Finset.mem_insert]
    constructor
    · rintro ⟨c, hc, hlt⟩ h
      have := h c (Or.inr hc) (fun h' => ha (h' ▸ hc))
      linarith
    · intro h
      by_contra hno
      push_neg at hno
      apply h
      rintro d (rfl | hd) hda
      · exact absurd rfl hda
      · exact lt_of_le_of_ne (hno d hd) fun h' => hda (hx h')
  rw [measureReal_def, measure_congr hae, prob_compl_eq_one_sub (measurableSet_argmaxSet T a),
    argmax_prob T (Finset.mem_insert_self a S), hT]
  rw [ENNReal.toReal_sub_of_le (by
      rw [ENNReal.inv_le_one]; exact_mod_cast (by omega : 1 ≤ S.card + 1)) ENNReal.one_ne_top]
  rw [ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_natCast]
  push_cast
  have : (S.card : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

theorem prob_pair {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (Measure.pi fun _ : Fin m => unifIcc).real {x | x a < x b} = 1 / 2 := by
  have e : {x : Fin m → ℝ | x a < x b} = argmaxSet {a, b} b := by
    ext x
    simp only [Set.mem_setOf_eq, argmaxSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro h d (rfl | rfl) hd
      · exact h
      · exact absurd rfl hd
    · intro h; exact h a (Or.inl rfl) hab
  rw [e, measureReal_def, argmax_prob _ (by simp), Finset.card_pair hab]
  norm_num

/-- Hoeffding for i.i.d. rows: indicator of a measurable set of score vectors. -/
theorem row_upper (n m : ℕ) (hn : 0 < n) (B : Set (Fin m → ℝ)) (hB : MeasurableSet B)
    {t : ℝ} (ht : 0 ≤ t) :
    (scoreMeasure n m).real {s | t ≤ ∑ v, (B.indicator (fun _ => (1 : ℝ)) (s v) -
        (Measure.pi fun _ : Fin m => unifIcc).real B)} ≤ Real.exp (-2 * t ^ 2 / n) := by
  set ν := Measure.pi fun _ : Fin m => unifIcc
  set g : (Fin m → ℝ) → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hB
  set μ := scoreMeasure n m
  have hind : iIndepFun (fun v (s : ScoreMatrix n m) => g (s v) - ν.real B) μ :=
    iIndepFun_pi (X := fun _ x => g x - ν.real B) (fun _ => (hg.sub_const _).aemeasurable)
  have hsub : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun s : ScoreMatrix n m => g (s v) - ν.real B)
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro v _
    have hmeas : AEMeasurable (fun s : ScoreMatrix n m => g (s v)) μ :=
      (hg.comp (measurable_pi_apply v)).aemeasurable
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) hmeas
      (Filter.Eventually.of_forall fun s => by
        simp only [g, Set.indicator]; split_ifs <;> simp)
    have hint : μ[fun s : ScoreMatrix n m => g (s v)] = ν.real B := by
      have hmp : MeasurePreserving (Function.eval v) μ ν :=
        measurePreserving_eval (μ := fun _ : Fin n => ν) v
      rw [← integral_indicator_one hB]
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map (measurable_pi_apply v).aemeasurable hg.aestronglyMeasurable]
      rfl
    rw [hint] at h; exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub ht
  refine h.trans (le_of_eq ?_)
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  field_simp
  ring

theorem card_filter_mem_eq_sum {n m : ℕ} (s : ScoreMatrix n m) (X : Set (Fin m → ℝ))
    [DecidablePred fun v => s v ∈ X] :
    ((Finset.univ.filter fun v => s v ∈ X).card : ℝ) = ∑ v, X.indicator (fun _ => (1 : ℝ)) (s v) := by
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl; intro v _; simp [Set.indicator]

open Classical in
theorem upper_tail (n m : ℕ) (hn : 0 < n) (B : Set (Fin m → ℝ)) (hB : MeasurableSet B) (β : ℝ)
    (hβ : (Measure.pi fun _ : Fin m => unifIcc).real B < β) :
    (scoreMeasure n m).real {s | β * n ≤ ((Finset.univ.filter fun v => s v ∈ B).card : ℝ)} ≤
      Real.exp (-2 * (β - (Measure.pi fun _ : Fin m => unifIcc).real B) ^ 2 * n) := by
  set p := (Measure.pi fun _ : Fin m => unifIcc).real B
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {s : ScoreMatrix n m | β * n ≤ ((Finset.univ.filter fun v => s v ∈ B).card : ℝ)} ⊆
      {s | (β - p) * n ≤ ∑ v, (B.indicator (fun _ => (1 : ℝ)) (s v) - p)} := by
    intro s hs
    simp only [Set.mem_setOf_eq] at hs ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : ((Finset.univ.filter fun v => s v ∈ B).card : ℝ) =
        ∑ v, B.indicator (fun _ => (1 : ℝ)) (s v) := by
      rw [Finset.natCast_card_filter]
      apply Finset.sum_congr rfl; intro v _; simp [Set.indicator]
    rw [← this]; linarith
  refine (measureReal_mono hsub).trans ((row_upper n m hn B hB (by nlinarith)).trans (le_of_eq ?_))
  congr 1; field_simp

open Classical in
theorem lower_tail (n m : ℕ) (hn : 0 < n) (B : Set (Fin m → ℝ)) (hB : MeasurableSet B) (β : ℝ)
    (hβ : β < (Measure.pi fun _ : Fin m => unifIcc).real B) :
    (scoreMeasure n m).real {s | ((Finset.univ.filter fun v => s v ∈ B).card : ℝ) < β * n} ≤
      Real.exp (-2 * ((Measure.pi fun _ : Fin m => unifIcc).real B - β) ^ 2 * n) := by
  set ν := Measure.pi fun _ : Fin m => unifIcc
  have hc : ν.real Bᶜ = 1 - ν.real B := probReal_compl_eq_one_sub hB
  have h := upper_tail n m hn Bᶜ hB.compl (1 - β) (by rw [hc]; linarith)
  rw [hc, show 1 - β - (1 - ν.real B) = ν.real B - β by ring] at h
  refine (measureReal_mono ?_).trans h
  intro s hs
  simp only [Set.mem_setOf_eq] at hs ⊢
  rw [card_filter_mem_eq_sum] at hs ⊢
  have hpt : ∀ x : Fin m → ℝ, B.indicator (fun _ => (1 : ℝ)) x + Bᶜ.indicator (fun _ => (1 : ℝ)) x = 1 := by
    intro x; by_cases hx : x ∈ B <;> simp [hx]
  have hsum : ∑ v, B.indicator (fun _ => (1 : ℝ)) (s v) + ∑ v, Bᶜ.indicator (fun _ => (1 : ℝ)) (s v)
      = n := by
    rw [← Finset.sum_add_distrib]; simp [hpt]
  nlinarith

theorem tendsto_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-2 * c ^ 2 * n)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have : 0 < 2 * c ^ 2 := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop this
  have := tendsto_neg_atTop_atBot.comp h
  refine this.congr fun n => ?_
  simp only [Function.comp]; ring
end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory ProbabilityTheory Filter Topology

def BWin {m : ℕ} (S : Finset (Fin m)) (a : Fin m) : Set (Fin m → ℝ) := {x | ∃ c ∈ S, x a < x c}

theorem measurableSet_BWin {m : ℕ} (S : Finset (Fin m)) (a : Fin m) : MeasurableSet (BWin S a) := by
  have : BWin S a = ⋃ c ∈ S, {x : Fin m → ℝ | x a < x c} := by ext x; simp [BWin]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun c _ =>
    measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply c)

def BDom {m : ℕ} (a b : Fin m) : Set (Fin m → ℝ) := {x | x a < x b}

theorem measurableSet_BDom {m : ℕ} (a b : Fin m) : MeasurableSet (BDom a b) :=
  measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)

/-- squeeze for `n → ∞` with `m` fixed -/
theorem tendsto_one_of_compl_le_n (m : ℕ) (A : ∀ n, Set (ScoreMatrix n m)) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, (scoreMeasure n m (A n)ᶜ).toReal ≤ b n) :
    Tendsto (fun n => scoreProb n m (A n)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n => 1 - b n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hle] with n hn
    linarith [one_sub_compl_le_scoreProb n m (A n)]
  · filter_upwards with n using scoreProb_le_one n m (A n)

theorem tendsto_zero_of_le_n (m : ℕ) (A : ∀ n, Set (ScoreMatrix n m)) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ᶠ n in atTop, scoreProb n m (A n) ≤ b n) :
    Tendsto (fun n => scoreProb n m (A n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ hle
  filter_upwards with n using scoreProb_nonneg n m (A n)

theorem scoreProb_univ (n m : ℕ) : scoreProb n m Set.univ = 1 := by
  simp [scoreProb]

theorem exists_card_eq (k m : ℕ) (hkm : k ≤ m) : ∃ S : Finset (Fin m), S.card = k :=
  ⟨Finset.univ.map (Fin.castLEEmb hkm), by simp⟩

open Classical in
theorem clause_win_one (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m) (α : ℝ)
    (hα : α < (k : ℝ) / (k + 1)) :
    Tendsto (fun n : ℕ => winningProb α k n m) atTop (𝓝 1) := by
  simp_rw [winningProb_eq_score]
  rcases hkm.lt_or_eq with hlt | heq
  · obtain ⟨S, hS⟩ := exists_card_eq k m hkm
    set p : ℝ := (k : ℝ) / (k + 1)
    have hp : ∀ a ∉ S, (Measure.pi fun _ : Fin m => unifIcc).real (BWin S a) = p := by
      intro a ha; rw [BWin, prob_beaten_by_committee S a ha, hS]
    refine tendsto_one_of_compl_le_n m _ (fun n => m * Real.exp (-2 * (p - α) ^ 2 * n)) ?_ ?_
    · simpa using (tendsto_exp_neg_mul (p - α) (by linarith)).const_mul (m : ℝ)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsub : (winningEventScore α k n m)ᶜ ⊆ ⋃ a ∈ Finset.univ \ S,
          {s : ScoreMatrix n m | ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ) < α * n} := by
        intro s hs
        by_contra hc
        apply hs
        simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, exists_prop,
          Set.mem_setOf_eq, not_exists, not_and, not_lt] at hc
        refine ⟨S, hS, fun a ha => (hc a ha).trans ?_⟩
        exact_mod_cast Finset.card_le_card fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BWin, Set.mem_setOf_eq] at hv ⊢
          exact hv
      calc (scoreMeasure n m (winningEventScore α k n m)ᶜ).toReal
          ≤ (scoreMeasure n m).real (⋃ a ∈ Finset.univ \ S,
              {s : ScoreMatrix n m | ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ) <
                α * n}) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ a ∈ Finset.univ \ S, (scoreMeasure n m).real
              {s : ScoreMatrix n m | ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ) <
                α * n} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _a ∈ Finset.univ \ S, Real.exp (-2 * (p - α) ^ 2 * n) := by
            apply Finset.sum_le_sum; intro a ha
            have ha' : a ∉ S := (Finset.mem_sdiff.1 ha).2
            have := lower_tail n m (by omega) (BWin S a) (measurableSet_BWin S a) α
              (by rw [hp a ha']; exact hα)
            rwa [hp a ha'] at this
        _ ≤ m * Real.exp (-2 * (p - α) ^ 2 * n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            have := Finset.card_le_univ (Finset.univ \ S)
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
  · subst heq
    have : ∀ n, winningEventScore α k n k = Set.univ := by
      intro n; ext s
      simp only [winningEventScore, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨Finset.univ, by simp, fun a ha => absurd (Finset.mem_univ a) ha⟩
    simp only [this, scoreProb_univ]
    exact tendsto_const_nhds

open Classical in
theorem clause_win_zero (k m : ℕ) (hk : 0 < k) (hmk : m ≠ k) (α : ℝ)
    (hα : (k : ℝ) / (k + 1) < α) :
    Tendsto (fun n : ℕ => winningProb α k n m) atTop (𝓝 0) := by
  simp_rw [winningProb_eq_score]
  rcases Nat.lt_or_gt_of_ne hmk with hlt | hgt
  · have : ∀ n, winningEventScore α k n m = ∅ := by
      intro n; ext s
      simp only [winningEventScore, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, hS, -⟩
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this; omega
    simp only [this]
    simpa [scoreProb] using (tendsto_const_nhds (x := (0 : ℝ)))
  · set p : ℝ := (k : ℝ) / (k + 1)
    set P := (Finset.univ : Finset (Fin m)).powersetCard k
    refine tendsto_zero_of_le_n m _
      (fun n => P.card * (m * Real.exp (-2 * (α - p) ^ 2 * n))) ?_ ?_
    · simpa using ((tendsto_exp_neg_mul (α - p) (by linarith)).const_mul (m : ℝ)).const_mul
        (P.card : ℝ)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsub : winningEventScore α k n m ⊆ ⋃ S ∈ P, ⋃ a ∈ Finset.univ \ S,
          {s : ScoreMatrix n m | α * n ≤ ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ)} := by
        rintro s ⟨S, hS, h⟩
        obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := S) (t := Finset.univ) (by simp [hS, hgt])
        simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, exists_prop,
          Set.mem_setOf_eq]
        refine ⟨S, by simp [P, Finset.mem_powersetCard, hS], a, ha, (h a ha).trans ?_⟩
        exact_mod_cast Finset.card_le_card fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BWin, Set.mem_setOf_eq] at hv ⊢
          exact hv
      calc scoreProb n m (winningEventScore α k n m)
          ≤ (scoreMeasure n m).real (⋃ S ∈ P, ⋃ a ∈ Finset.univ \ S,
              {s : ScoreMatrix n m | α * n ≤ ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ)}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ S ∈ P, (scoreMeasure n m).real (⋃ a ∈ Finset.univ \ S,
              {s : ScoreMatrix n m | α * n ≤ ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ)}) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _S ∈ P, (m * Real.exp (-2 * (α - p) ^ 2 * n)) := by
            apply Finset.sum_le_sum; intro S hSP
            have hSc : S.card = k := (Finset.mem_powersetCard.1 hSP).2
            refine (measureReal_biUnion_finset_le _ _).trans ?_
            calc ∑ a ∈ Finset.univ \ S, (scoreMeasure n m).real {s : ScoreMatrix n m |
                  α * n ≤ ((Finset.univ.filter fun v => s v ∈ BWin S a).card : ℝ)}
                ≤ ∑ _a ∈ Finset.univ \ S, Real.exp (-2 * (α - p) ^ 2 * n) := by
                  apply Finset.sum_le_sum; intro a ha
                  have ha' : a ∉ S := (Finset.mem_sdiff.1 ha).2
                  have hp : (Measure.pi fun _ : Fin m => unifIcc).real (BWin S a) = p := by
                    rw [BWin, prob_beaten_by_committee S a ha', hSc]
                  have := upper_tail n m (by omega) (BWin S a) (measurableSet_BWin S a) α
                    (by rw [hp]; exact hα)
                  rwa [hp] at this
              _ ≤ m * Real.exp (-2 * (α - p) ^ 2 * n) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  gcongr
                  have := Finset.card_le_univ (Finset.univ \ S)
                  simp only [Fintype.card_fin] at this
                  exact_mod_cast this
        _ = P.card * (m * Real.exp (-2 * (α - p) ^ 2 * n)) := by
            rw [Finset.sum_const, nsmul_eq_mul]


open Classical in
theorem clause_dom_one (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m) (α : ℝ) (hα : α < 1 / 2) :
    Tendsto (fun n : ℕ => dominatingProb α k n m) atTop (𝓝 1) := by
  simp_rw [dominatingProb_eq_score]
  rcases hkm.lt_or_eq with hlt | heq
  · obtain ⟨S, hS⟩ := exists_card_eq k m hkm
    obtain ⟨b0, hb0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hp : ∀ a ∉ S, (Measure.pi fun _ : Fin m => unifIcc).real (BDom a b0) = 1 / 2 := by
      intro a ha; exact prob_pair (fun h => ha (h ▸ hb0))
    refine tendsto_one_of_compl_le_n m _
      (fun n => m * Real.exp (-2 * (1 / 2 - α) ^ 2 * n)) ?_ ?_
    · simpa using (tendsto_exp_neg_mul (1 / 2 - α) (by linarith)).const_mul (m : ℝ)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsub : (domEventScore α k n m)ᶜ ⊆ ⋃ a ∈ Finset.univ \ S,
          {s : ScoreMatrix n m | ((Finset.univ.filter fun v => s v ∈ BDom a b0).card : ℝ) < α * n} := by
        intro s hs
        by_contra hc
        apply hs
        simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, exists_prop,
          Set.mem_setOf_eq, not_exists, not_and, not_lt] at hc
        refine ⟨S, hS, fun a ha => ⟨b0, hb0, (hc a ha).trans ?_⟩⟩
        exact_mod_cast Finset.card_le_card fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BDom, Set.mem_setOf_eq] at hv ⊢
          exact hv
      calc (scoreMeasure n m (domEventScore α k n m)ᶜ).toReal
          ≤ (scoreMeasure n m).real (⋃ a ∈ Finset.univ \ S,
              {s : ScoreMatrix n m | ((Finset.univ.filter fun v => s v ∈ BDom a b0).card : ℝ) <
                α * n}) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ a ∈ Finset.univ \ S, (scoreMeasure n m).real
              {s : ScoreMatrix n m | ((Finset.univ.filter fun v => s v ∈ BDom a b0).card : ℝ) <
                α * n} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _a ∈ Finset.univ \ S, Real.exp (-2 * (1 / 2 - α) ^ 2 * n) := by
            apply Finset.sum_le_sum; intro a ha
            have ha' : a ∉ S := (Finset.mem_sdiff.1 ha).2
            have := lower_tail n m (by omega) (BDom a b0) (measurableSet_BDom a b0) α
              (by rw [hp a ha']; exact hα)
            rwa [hp a ha'] at this
        _ ≤ m * Real.exp (-2 * (1 / 2 - α) ^ 2 * n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            have := Finset.card_le_univ (Finset.univ \ S)
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
  · subst heq
    have : ∀ n, domEventScore α k n k = Set.univ := by
      intro n; ext s
      simp only [domEventScore, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨Finset.univ, by simp, fun a ha => absurd (Finset.mem_univ a) ha⟩
    simp only [this, scoreProb_univ]
    exact tendsto_const_nhds

open Classical in
theorem clause_dom_zero (k m : ℕ) (hk : 0 < k) (hmk : m ≠ k) (α : ℝ) (hα : 1 / 2 < α) :
    Tendsto (fun n : ℕ => dominatingProb α k n m) atTop (𝓝 0) := by
  simp_rw [dominatingProb_eq_score]
  rcases Nat.lt_or_gt_of_ne hmk with hlt | hgt
  · have : ∀ n, domEventScore α k n m = ∅ := by
      intro n; ext s
      simp only [domEventScore, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, hS, -⟩
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this; omega
    simp only [this]
    simpa [scoreProb] using (tendsto_const_nhds (x := (0 : ℝ)))
  · set P := (Finset.univ : Finset (Fin m)).powersetCard k
    refine tendsto_zero_of_le_n m _
      (fun n => P.card * (m * (m * Real.exp (-2 * (α - 1 / 2) ^ 2 * n)))) ?_ ?_
    · simpa using (((tendsto_exp_neg_mul (α - 1 / 2) (by linarith)).const_mul (m : ℝ)).const_mul
        (m : ℝ)).const_mul (P.card : ℝ)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      set F : Finset (Fin m) → Fin m → Fin m → Set (ScoreMatrix n m) := fun S a b =>
        {s | α * n ≤ ((Finset.univ.filter fun v => s v ∈ BDom a b).card : ℝ)}
      have hsub : domEventScore α k n m ⊆ ⋃ S ∈ P, ⋃ a ∈ Finset.univ \ S, ⋃ b ∈ S, F S a b := by
        rintro s ⟨S, hS, h⟩
        obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := S) (t := Finset.univ) (by simp [hS, hgt])
        obtain ⟨b, hb, hab⟩ := h a ha
        simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, exists_prop]
        refine ⟨S, by simp [P, Finset.mem_powersetCard, hS], a, ha, b, hb, ?_⟩
        simp only [F, Set.mem_setOf_eq]
        refine hab.trans ?_
        exact_mod_cast Finset.card_le_card fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BDom, Set.mem_setOf_eq] at hv ⊢
          exact hv
      have hF : ∀ S ∈ P, ∀ a ∈ Finset.univ \ S, ∀ b ∈ S,
          (scoreMeasure n m).real (F S a b) ≤ Real.exp (-2 * (α - 1 / 2) ^ 2 * n) := by
        intro S _ a ha b hb
        have hab : a ≠ b := fun h => (Finset.mem_sdiff.1 ha).2 (h ▸ hb)
        have hp := prob_pair hab
        have := upper_tail n m (by omega) (BDom a b) (measurableSet_BDom a b) α
          (by rw [BDom, hp]; exact hα)
        rwa [BDom, hp] at this
      have hcardS : ∀ S : Finset (Fin m), ((Finset.univ \ S).card : ℝ) ≤ m := by
        intro S
        have := Finset.card_le_univ (Finset.univ \ S)
        simp only [Fintype.card_fin] at this
        exact_mod_cast this
      have hcardS' : ∀ S : Finset (Fin m), (S.card : ℝ) ≤ m := by
        intro S
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        exact_mod_cast this
      set e := Real.exp (-2 * (α - 1 / 2) ^ 2 * n)
      have he : 0 ≤ e := (Real.exp_pos _).le
      calc scoreProb n m (domEventScore α k n m)
          ≤ (scoreMeasure n m).real (⋃ S ∈ P, ⋃ a ∈ Finset.univ \ S, ⋃ b ∈ S, F S a b) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ S ∈ P, ∑ a ∈ Finset.univ \ S, ∑ b ∈ S, (scoreMeasure n m).real (F S a b) := by
            refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
            refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            exact measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _S ∈ P, (m * (m * e)) := by
            apply Finset.sum_le_sum; intro S hS
            calc ∑ a ∈ Finset.univ \ S, ∑ b ∈ S, (scoreMeasure n m).real (F S a b)
                ≤ ∑ _a ∈ Finset.univ \ S, ∑ _b ∈ S, e :=
                  Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hF S hS a ha b hb
              _ = ((Finset.univ \ S).card : ℝ) * ((S.card : ℝ) * e) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ m * (m * e) := by
                  have h1 := hcardS S
                  have h2 := hcardS' S
                  have h3 : (0 : ℝ) ≤ (S.card : ℝ) * e := by positivity
                  calc ((Finset.univ \ S).card : ℝ) * ((S.card : ℝ) * e)
                      ≤ m * ((S.card : ℝ) * e) := mul_le_mul_of_nonneg_right h1 h3
                    _ ≤ m * (m * e) := by gcongr
        _ = P.card * (m * (m * e)) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem manyVotersThresholds_aux (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m : ℕ) (hm : 0 < m) :
    (k ≤ m → α < (k : ℝ) / (k + 1) →
        Tendsto (fun n : ℕ => winningProb α k n m) atTop (𝓝 1)) ∧
      (m ≠ k → (k : ℝ) / (k + 1) < α →
        Tendsto (fun n : ℕ => winningProb α k n m) atTop (𝓝 0)) ∧
      (k ≤ m → α < 1 / 2 →
        Tendsto (fun n : ℕ => dominatingProb α k n m) atTop (𝓝 1)) ∧
      (m ≠ k → 1 / 2 < α →
        Tendsto (fun n : ℕ => dominatingProb α k n m) atTop (𝓝 0)) :=
  ⟨fun h1 h2 => clause_win_one k m hk h1 α h2, fun h1 h2 => clause_win_zero k m hk h1 α h2,
    fun h1 h2 => clause_dom_one k m hk h1 α h2, fun h1 h2 => clause_dom_zero k m hk h1 α h2⟩
end WinningLimitAverage

theorem solution (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ)
    (hm : 0 < m) :
    (k ≤ m → α < (k : ℝ) / (k + 1) →
        Filter.Tendsto (fun n : ℕ => WinningLimitAverage.winningProb α k n m) Filter.atTop
          (nhds 1)) ∧
      (m ≠ k → (k : ℝ) / (k + 1) < α →
        Filter.Tendsto (fun n : ℕ => WinningLimitAverage.winningProb α k n m) Filter.atTop
          (nhds 0)) ∧
      (k ≤ m → α < 1 / 2 →
        Filter.Tendsto (fun n : ℕ => WinningLimitAverage.dominatingProb α k n m) Filter.atTop
          (nhds 1)) ∧
      (m ≠ k → 1 / 2 < α →
        Filter.Tendsto (fun n : ℕ => WinningLimitAverage.dominatingProb α k n m) Filter.atTop
          (nhds 0)) :=
  WinningLimitAverage.manyVotersThresholds_aux k hk α hα0 hα1 m hm
