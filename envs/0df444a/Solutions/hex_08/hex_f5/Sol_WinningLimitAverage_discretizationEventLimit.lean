-- Prove2me | solution 1 for WinningLimitAverage.discretizationEventLimit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:28:05.96618+00:00
-- url     : https://prove2.me/submissions/aa2c466f-f0b8-4ba0-a69d-9645c4a7ca06

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold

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

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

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

/-- Deterministic discretisation (proof of Lemma 4.5, printed pp. 28–29). -/
theorem exists_DS_above (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (x : Fin n → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1)
    (hP : dsBase m ^ (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2) < ∏ v, (1 - x v)) :
    ∃ β ∈ DS n m, dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n β ∧
      (Finset.univ.filter fun v => x v < β v).card = n := by
  set b := dsBase m with hb
  have hb0 : 0 < b := dsBase_pos hm
  have hb1 : b < 1 := dsBase_lt_one hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set N2 : ℝ := (n : ℝ) ^ 2 with hN2
  have hN2pos : 0 < N2 := by positivity
  set e : ℝ := (N2 + 1) / N2 with he
  set y : Fin n → ℝ := fun v => 1 - x v
  have hy01 : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := fun v => ⟨by simp [y]; exact (hx v).2,
    by simp [y]; exact (hx v).1⟩
  set P := ∏ v, y v
  have hbe : 0 < b ^ e := Real.rpow_pos_of_pos hb0 _
  have hPpos : 0 < P := hbe.trans hP
  have hyP : ∀ v, P ≤ y v := by
    intro v
    rw [show P = y v * ∏ w ∈ Finset.univ.erase v, y w from
      (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm]
    have : ∏ w ∈ Finset.univ.erase v, y w ≤ 1 :=
      Finset.prod_le_one (fun w _ => (hy01 w).1) (fun w _ => (hy01 w).2)
    nlinarith [(hy01 v).1]
  -- level exponent
  set ex : ℕ → ℝ := fun p => e * ((p : ℝ) / N2)
  have hlev : ∀ p, 1 - dsLevel n m p = b ^ ex p := by
    intro p; simp [dsLevel, ex, b, e, N2]
  have hexists : ∀ v, ∃ p : ℕ, b ^ ex p < y v := by
    intro v
    refine ⟨n ^ 2, ?_⟩
    have : ex (n ^ 2) = e := by simp [ex, N2]; field_simp
    rw [this]; exact hP.trans_le (hyP v)
  classical
  let p : Fin n → ℕ := fun v => Nat.find (hexists v)
  have hp_spec : ∀ v, b ^ ex (p v) < y v := fun v => Nat.find_spec (hexists v)
  have hp_le : ∀ v, p v ≤ n ^ 2 := by
    intro v
    apply Nat.find_min'
    have : ex (n ^ 2) = e := by simp [ex, N2]; field_simp
    rw [this]; exact hP.trans_le (hyP v)
  have hp_pos : ∀ v, 1 ≤ p v := by
    intro v
    by_contra h
    have h0 : p v = 0 := by omega
    have := hp_spec v
    rw [h0] at this
    simp [ex] at this
    linarith [(hy01 v).2]
  have hp_min : ∀ v, y v ≤ b ^ ex (p v - 1) := by
    intro v
    have := Nat.find_min (hexists v) (show p v - 1 < p v by have := hp_pos v; omega)
    exact not_lt.1 this
  set β : Fin n → ℝ := fun v => dsLevel n m (p v)
  have hc : ∀ v, y v * b ^ (e / N2) ≤ 1 - β v := by
    intro v
    simp only [β]
    rw [hlev]
    have hsplit : ex (p v) = ex (p v - 1) + e / N2 := by
      simp only [ex]
      have : ((p v : ℕ) : ℝ) = ((p v - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (hp_pos v)]; ring
      rw [this]; ring
    rw [hsplit, Real.rpow_add hb0]
    exact mul_le_mul_of_nonneg_right (hp_min v) (Real.rpow_nonneg hb0.le _)
  refine ⟨β, fun v => ⟨p v, hp_pos v, hp_le v, rfl⟩, ?_, ?_⟩
  · -- the summary bound
    set c := b ^ (e / N2)
    have hc0 : 0 < c := Real.rpow_pos_of_pos hb0 _
    set q : ℝ := ((n : ℝ) - 1) / n
    have hq : 0 < q := div_pos (by linarith) (by linarith)
    have hprod : P * c ^ n ≤ ∏ v, (1 - β v) := by
      have : ∏ v, (y v * c) = P * c ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← this]
      exact Finset.prod_le_prod (fun v _ => mul_nonneg (hy01 v).1 hc0.le) (fun v _ => hc v)
    have h1 : (P * c ^ n) ^ q ≤ scoreSummary n β :=
      Real.rpow_le_rpow (by positivity) hprod hq.le
    have h2 : (b ^ e) ^ q * (c ^ n) ^ q < (P * c ^ n) ^ q := by
      rw [Real.mul_rpow hPpos.le (by positivity)]
      exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hbe.le hP hq) (by positivity)
    have h3 : (b ^ e) ^ q * (c ^ n) ^ q = b ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) := by
      rw [← Real.rpow_mul hb0.le, show c ^ n = b ^ (e / N2 * n) by
        rw [Real.rpow_mul hb0.le, Real.rpow_natCast], ← Real.rpow_mul hb0.le,
        ← Real.rpow_add hb0]
      congr 1
      simp only [e, N2, q]
      field_simp
      ring
    linarith
  · rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro v _
    have := hp_spec v
    simp only [β]
    have h := hlev (p v)
    simp only [y] at this
    linarith

theorem eventAD_compl_le (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    (scoreMeasure n m (eventAD n m)ᶜ).toReal ≤
      m * ((dsBase m ^ (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2)) ^ θ * (1 / (1 - θ)) ^ n) := by
  set t := dsBase m ^ (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2)
  have ht : 0 < t := Real.rpow_pos_of_pos (dsBase_pos hm) _
  set E : Set (Fin n → ℝ) := {x | ∏ v, (1 - x v) ≤ t}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hsub : (eventAD n m)ᶜ ≤ᵐ[scoreMeasure n m] ⋃ a : Fin m, {s | (fun v => s v a) ∈ E} := by
    filter_upwards [ae_scoreMeasure_mem_Icc n m] with s hs
    show s ∈ (eventAD n m)ᶜ → s ∈ ⋃ a : Fin m, {s | (fun v => s v a) ∈ E}
    intro hnot
    rw [Set.mem_iUnion]
    by_contra hcon
    apply hnot
    intro a
    have h := fun a => not_exists.1 hcon a
    have ha : t < ∏ v, (1 - s v a) := by
      have := h a
      simp only [Set.mem_setOf_eq, E, not_le] at this
      exact this
    exact exists_DS_above n m hn hm (fun v => s v a) (fun v => hs v a) ha
  have h1 : scoreMeasure n m (eventAD n m)ᶜ ≤
      ∑ a : Fin m, scoreMeasure n m {s | (fun v => s v a) ∈ E} :=
    (measure_mono_ae hsub).trans (measure_iUnion_fintype_le _ _)
  simp_rw [scoreMeasure_column n m _ E hE] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (measure_ne_top _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
  refine h2.trans ?_
  exact mul_le_mul_of_nonneg_left (prod_uniform_tail_le n hθ0 hθ1 ht) (Nat.cast_nonneg _)

theorem discretizationEventLimit_aux (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => scoreProb n m (eventAD n m)) atTop (𝓝 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set N2 : ℝ := (n : ℝ) ^ 2
  have hN2 : 0 < N2 := by positivity
  set θ : ℝ := (2 * N2 + 1) / (2 * (N2 + 1))
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
  set δ : ℝ := 1 / (2 * N2)
  have hδ : 0 < δ := by positivity
  have hexp : (N2 + 1) / N2 * θ = 1 + δ := by
    simp only [θ, δ]; field_simp
  apply tendsto_scoreProb_one_of_compl_le _
    (fun m => (1 / (1 - θ)) ^ n * ((m : ℝ) * (2 * Real.log m / m) ^ (1 + δ)))
  · have := (tendsto_mul_log_div_rpow 2 δ (by norm_num) hδ).const_mul ((1 / (1 - θ)) ^ n)
    simpa using this
  · filter_upwards [eventually_ge_atTop 2] with m hm
    refine (eventAD_compl_le n m hn hm hθ0 hθ1).trans (le_of_eq ?_)
    rw [← Real.rpow_mul (dsBase_nonneg m), hexp]
    simp only [dsBase]
    ring

end WinningLimitAverage

open WinningLimitAverage Filter Topology

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => scoreProb n m (eventAD n m)) atTop (𝓝 1) :=
  discretizationEventLimit_aux n hn
