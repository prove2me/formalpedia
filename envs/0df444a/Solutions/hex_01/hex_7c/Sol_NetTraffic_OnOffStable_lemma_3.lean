-- Prove2me | solution 1 for NetTraffic.OnOffStable.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:38:55.854346+00:00
-- url     : https://prove2.me/submissions/25a61911-bab9-4321-929e-a1e267486d44

import Mathlib
import Definitions.hex_f1.hex_3e.Def_NetTraffic_OnOffStable_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set NetTraffic.OnOffStable
open NetTraffic.PoissonStable (Fbar b)
open scoped ENNReal

private lemma tail_anti (F : Measure ℝ) [IsProbabilityMeasure F] : Antitone (Fbar F) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

private lemma tail_bounds {F G : Measure ℝ} {α β : ℝ} (h : HeavyTails F G α β) :
    ∃ a q r : ℝ, 0 < a ∧ 2 < q ∧ 0 < r ∧ r < 4 ∧ ∀ x ≥ a,
      0 < Fbar F x ∧ q * Fbar F (2 * x) ≤ Fbar F x ∧ Fbar F x ≤ r * Fbar F (2 * x) := by
  have low : (2 : ℝ) < 2 ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h.one_lt
  have high : (2 : ℝ) ^ α < 4 := by
    have hu := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num)
      (h.lt_off.trans h.off_lt_two)
    norm_num at hu
    exact hu
  obtain ⟨q, hq, hq'⟩ := exists_between low
  obtain ⟨r, hr, hr'⟩ := exists_between high
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hl := h.sv_on.2 2 (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
    (h.sv_on.1.and ((hl.eventually (gt_mem_nhds ((one_lt_div hq0).mpr hq'))).and
      (hl.eventually (lt_mem_nhds ((div_lt_one hr0).mpr hr))))))
  refine ⟨a, q, r, (ha a le_rfl).1, hq, hr0, hr', ?_⟩
  intro x hx
  obtain ⟨hx0, hp, hu, hd⟩ := ha x hx
  have hu' := (div_lt_iff₀ hp).mp hu
  have hd' := (lt_div_iff₀ hp).mp hd
  unfold Lsv at hp hu' hd'
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le, div_mul_eq_mul_div] at hu' hd'
  have pos : 0 < Fbar F x := lt_of_le_of_ne measureReal_nonneg (fun e => by simp [← e] at hp)
  refine ⟨pos, ?_, ?_⟩
  · apply le_of_lt
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ) ^ α * x ^ α by positivity)
    linarith only [(lt_div_iff₀ hq0).mp hu']
  · apply le_of_lt
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ) ^ α * x ^ α by positivity)
    linarith only [(div_lt_iff₀ hr0).mp hd']

private lemma quantile_lower (F : Measure ℝ) [IsProbabilityMeasure F] {t x : ℝ}
    (ht : 0 ≤ t) (hx : 1 < t * Fbar F x) : x ≤ b F t := by
  have hz : Tendsto (Fbar F) atTop (𝓝 0) := by
    simpa [setIntegral_const] using!
      (tendsto_integral_Ioi_zero (μ := F) (f := fun _ => (1 : ℝ))
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  have h := hz.const_mul t
  rw [mul_zero] at h
  obtain ⟨y, hy, hy'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.eventually (gt_mem_nhds zero_lt_one))).exists
  unfold b
  refine le_csInf ?_ ?_
  · exact ⟨y, hy, hy'.le⟩
  rintro z ⟨_, hz'⟩
  by_contra! hlt
  exact hx.not_ge ((mul_le_mul_of_nonneg_left (tail_anti F hlt.le) ht).trans hz')

private lemma slow_scale {F : Measure ℝ} [IsProbabilityMeasure F] {M : ℝ → ℕ}
    (hm : SourceCount M) (hc : Condition1 F M) {a q : ℝ} (ha : 0 < a) (hq : 2 < q)
    (hp : 0 < Fbar F a) (hs : ∀ x ≥ a, q * Fbar F (2 * x) ≤ Fbar F x) :
    (∀ᶠ T in atTop, 0 < b F ((M T : ℝ) * T)) ∧
    Tendsto (fun T => (M T : ℝ) * T ^ 2 * Fbar F T / b F ((M T : ℝ) * T)) atTop (𝓝 0) := by
  have hB : ∀ᶠ T in atTop, a ≤ b F ((M T : ℝ) * T) := by
    filter_upwards [hm.tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 / Fbar F a),
      eventually_gt_atTop (0 : ℝ)] with T hmT hT ht
    apply quantile_lower F (by positivity)
    exact ((div_lt_iff₀ hp).mp hT).trans_le (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left ht.le (by exact_mod_cast hmT)) hp.le)
  have hpos := hB.mono (fun T h => ha.trans_le h)
  refine ⟨hpos, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro k hk
    filter_upwards [hpos] with T ht
    have hft : 0 ≤ Fbar F T := measureReal_nonneg
    exact hk.trans_le (by positivity)
  intro ε hε
  have hbase : 1 < q / 2 := by linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 / ε) hbase
  unfold Condition1 at hc
  filter_upwards [hB, eventually_gt_atTop (0 : ℝ),
    hc.eventually (gt_mem_nhds (show 0 < 1 / (2 * (2 : ℝ) ^ N) by positivity))] with T hbt ht hsmall
  let B := b F ((M T : ℝ) * T)
  have hb : 0 < B := ha.trans_le hbt
  have hscale : 2 ^ N < T / (2 * B) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    change B / T < _ at hsmall
    linarith only [(div_lt_div_iff₀ ht (by positivity)).mp hsmall]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (n := N) (by norm_num : (1 : ℝ) ≤ 2)).trans hscale.le)
    (by norm_num : (1 : ℝ) < 2)
  have hNn : N ≤ n := by
    by_contra! hlt
    exact (hscale.trans hn').not_ge (pow_le_pow_right₀ (by norm_num) (show n + 1 ≤ N from hlt))
  have he := hN.trans_le (pow_le_pow_right₀ hbase.le hNn)
  rw [div_pow] at he
  have hq0 : 0 < q := by linarith
  have hd (m : ℕ) : q ^ m * Fbar F (2 ^ m * (2 * B)) ≤ Fbar F (2 * B) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hx := hs (2 ^ m * (2 * B)) ((show a ≤ 2 * B by linarith).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
      rw [pow_succ, pow_succ', mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hq0.le m)).trans ih
  have hcut : (M T : ℝ) * T * Fbar F (2 * B) ≤ 1 := by
    by_contra! hbad
    have hle : 2 * B ≤ B := quantile_lower F (by positivity) hbad
    linarith
  have hmT : q ^ n * ((M T : ℝ) * T * Fbar F T) ≤ 1 := by
    rw [mul_left_comm]
    apply le_trans _ hcut
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (tail_anti F ((le_div_iff₀ (by positivity)).mp hn))
      (pow_nonneg hq0.le n)).trans (hd n)
  have hsmall' : T < ε * q ^ n * B := by
    rw [pow_succ] at hn'
    have hk := (div_lt_div_iff₀ hε (by positivity)).mp he
    linarith only [(div_lt_iff₀ (by positivity)).mp hn', mul_lt_mul_of_pos_right hk hb]
  apply (div_lt_iff₀ hb).mpr
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hq0.le n)
  linarith only [mul_le_mul_of_nonneg_right hmT ht.le, hsmall']

private lemma eq_support (F : Measure ℝ) : ∀ᵐ x ∂eqLaw F, 0 < x := by
  unfold eqLaw
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private lemma tail_integral_bound {F : Measure ℝ} [IsProbabilityMeasure F]
    [IsProbabilityMeasure (eqLaw F)] (hmean : 0 ≤ mean F) {a q : ℝ} (ha : 0 < a) (hq : 2 < q)
    (hs : ∀ x ≥ a, q * Fbar F (2 * x) ≤ Fbar F x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ≥ a, (eqLaw F).real (Ioi x) ≤ D * x * Fbar F x := by
  let f := fun x => Fbar F x / mean F
  have hf : Antitone f := fun _ _ h => div_le_div_of_nonneg_right (tail_anti F h) hmean
  have hp (x) : 0 ≤ f x := div_nonneg measureReal_nonneg hmean
  have hden : Measurable (fun x => ENNReal.ofReal (f x)) := hf.measurable.ennreal_ofReal
  have hi : IntegrableOn f (Ioi 0) := by
    have hi' : Integrable (fun _ : ℝ => (1 : ℝ)) (eqLaw F) := integrable_const _
    unfold eqLaw at hi'
    rw [integrable_withDensity_iff_integrable_smul' hden (by simp)] at hi'
    simpa [ENNReal.toReal_ofReal (hp _), IntegrableOn] using! hi'
  have hq' : 0 < 1 - 2 / q := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  refine ⟨(mean F)⁻¹ / (1 - 2 / q), by positivity, ?_⟩
  intro x hx
  have hx0 := ha.trans_le hx
  have hx2 : x ≤ 2 * x := by linarith
  have hi' := hi.mono_set (Ioi_subset_Ioi hx0.le)
  have h2 : IntegrableOn (fun s => f (2 * s)) (Ioi x) :=
    (integrableOn_Ioi_comp_mul_left_iff f x (by norm_num : (0 : ℝ) < 2)).mpr
      (hi'.mono_set (Ioi_subset_Ioi hx2))
  have hdom : (∫ s in Ioi x, f (2 * s)) ≤ ∫ s in Ioi x, f s / q := by
    apply integral_mono_ae h2 (hi'.integrable.div_const q)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
    apply (le_div_iff₀ (by linarith : 0 < q)).mpr
    unfold f
    rw [div_mul_eq_mul_div, mul_comm _ q]
    exact div_le_div_of_nonneg_right (hs s (hx.trans (le_of_lt hs'))) hmean
  rw [integral_comp_mul_left_Ioi f x (by norm_num : (0 : ℝ) < 2), smul_eq_mul,
    integral_div q f] at hdom
  have hfirst : (∫ s in Ioi x, f s) - (∫ s in Ioi (2 * x), f s) ≤ x * f x := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi hi' hx2, intervalIntegral.integral_of_le hx2]
    calc
      _ ≤ ∫ _ in Ioc x (2 * x), f x := by
        apply integral_mono_ae (hi'.mono_set Ioc_subset_Ioi_self) (integrableOn_const measure_Ioc_lt_top.ne)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
        exact hf hs'.1.le
      _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hx2, smul_eq_mul]; ring
  have heq : (eqLaw F).real (Ioi x) = ∫ s in Ioi x, f s := by
    have hh := setIntegral_withDensity_eq_setIntegral_toReal_smul
      (μ := volume.restrict (Ioi (0 : ℝ))) hden (by simp) (fun _ => (1 : ℝ))
      (measurableSet_Ioi (a := x))
    rw [setIntegral_const, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx0.le)] at hh
    simpa [ENNReal.toReal_ofReal (hp _)] using! hh
  rw [heq, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hq']
  unfold f at hfirst hdom ⊢
  simp only [div_eq_mul_inv] at hfirst hdom ⊢
  linarith only [hdom, hfirst]

private lemma cap_int (F : Measure ℝ) [IsProbabilityMeasure (eqLaw F)] {T : ℝ} (ht : 0 ≤ T) :
    Integrable (fun x => min T x) (eqLaw F) := by
  apply Integrable.of_bound (by fun_prop) T
  filter_upwards [eq_support F] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht hx.le)]
  exact min_le_left _ _

private lemma cap_bound {F : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure (eqLaw F)]
    {a r D : ℝ} (ha : 0 < a) (hr' : r < 4) (hD : 0 ≤ D)
    (hp : 0 < Fbar F (2 * a)) (hs : ∀ x ≥ a, Fbar F x ≤ r * Fbar F (2 * x))
    (hJ : ∀ x ≥ a, (eqLaw F).real (Ioi x) ≤ D * x * Fbar F x) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ a, (∫ s, min T s ∂eqLaw F) ≤ C * T ^ 2 * Fbar F T := by
  let C := max (1 / (a * Fbar F (2 * a))) (D * r / (4 - r))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbase : 1 ≤ C * (a * Fbar F (2 * a)) := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have hstep : (C + D) * r ≤ 4 * C := by
    have hc : D * r / (4 - r) ≤ C := le_max_right _ _
    linarith [(div_le_iff₀ (by linarith : 0 < 4 - r)).mp hc]
  have base (T : ℝ) (ht : a ≤ T) (hu : T ≤ 2 * a) :
      (∫ s, min T s ∂eqLaw F) ≤ C * T ^ 2 * Fbar F T := by
    have ht0 := ha.trans_le ht
    have h1 := hbase.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ht (tail_anti F hu) hp.le ht0.le) hC.le)
    calc
      _ ≤ ∫ _ : ℝ, T ∂eqLaw F := integral_mono (cap_int F ht0.le) (integrable_const _)
        (fun _ => min_le_left _ _)
      _ ≤ _ := by simp; linarith only [mul_le_mul_of_nonneg_left h1 ht0.le]
  have bound (n : ℕ) (T : ℝ) (ht : a ≤ T) (hu : T ≤ 2 ^ n * a) :
      (∫ s, min T s ∂eqLaw F) ≤ C * T ^ 2 * Fbar F T := by
    induction n generalizing T with
    | zero => exact base T ht (by simp at hu; linarith)
    | succ n ih =>
      by_cases hsmall : T ≤ 2 * a
      · exact base T ht hsmall
      let x := T / 2
      have hx : a ≤ x := by unfold x; linarith
      have hx0 := ha.trans_le hx
      have he : T = 2 * x := by unfold x; ring
      have hprev := ih x hx (by rw [pow_succ] at hu; unfold x; linarith)
      have hinc : (∫ s, min T s ∂eqLaw F) ≤
          (∫ s, min x s ∂eqLaw F) + x * (eqLaw F).real (Ioi x) := by
        have hind : Integrable ((Ioi x).indicator (fun _ => x)) (eqLaw F) :=
          (integrable_const _).indicator measurableSet_Ioi
        calc
          _ ≤ ∫ s, min x s + (Ioi x).indicator (fun _ => x) s ∂eqLaw F := by
            apply integral_mono (cap_int F (ha.trans_le ht).le) ((cap_int F hx0.le).add hind)
            intro s
            change min T s ≤ min x s + (Ioi x).indicator (fun _ => x) s
            by_cases hh : x < s
            · rw [indicator_of_mem (mem_Ioi.mpr hh), min_eq_left hh.le]
              exact (min_le_left _ _).trans (by linarith)
            · rw [indicator_of_notMem (mt mem_Ioi.mp hh), add_zero, min_eq_right (not_lt.mp hh)]
              exact min_le_right _ _
          _ = _ := by
            rw [integral_add (cap_int F hx0.le) hind, integral_indicator measurableSet_Ioi,
              setIntegral_const, smul_eq_mul, mul_comm _ x]
      have hfx : 0 ≤ Fbar F T := measureReal_nonneg
      have hrel : Fbar F x ≤ r * Fbar F T := by rw [he]; exact hs x hx
      calc
        _ ≤ (C + D) * x ^ 2 * Fbar F x := by
          linarith only [hinc, hprev, mul_le_mul_of_nonneg_left (hJ x hx) hx0.le]
        _ ≤ (C + D) * x ^ 2 * (r * Fbar F T) := mul_le_mul_of_nonneg_left hrel (by positivity)
        _ ≤ C * T ^ 2 * Fbar F T := by
          have hh := mul_le_mul_of_nonneg_right hstep (show 0 ≤ x ^ 2 * Fbar F T by positivity)
          rw [he] at hh ⊢
          linarith only [hh]
  refine ⟨C, hC, ?_⟩
  intro T ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / a) (by norm_num : (1 : ℝ) < 2)
  exact bound n T ht ((div_lt_iff₀ ha).mp hn).le

private lemma source_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Measure ℝ} [IsProbabilityMeasure (eqLaw F)] {s : Source Ω}
    (hs : IsOnOffSource P F G s) {T : ℝ} (ht : 0 ≤ T) :
    let Y := fun ω => s.B ω * min T (s.X0 ω)
    Integrable Y P ∧ (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧ (∫ ω, Y ω ∂P) ≤ ∫ x, min T x ∂eqLaw F := by
  have hB : Measurable s.B := hs.measurable (Sum.inl 0)
  have hX : Measurable s.X0 := hs.measurable (Sum.inl 1)
  have hb : ∀ᵐ ω ∂P, s.B ω = 0 ∨ s.B ω = 1 := by
    apply ae_of_ae_map hB.aemeasurable (p := fun x => x = 0 ∨ x = 1)
    rw [hs.law_B, ae_iff]
    simp [bernoulliLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]
  have hx : ∀ᵐ ω ∂P, 0 < s.X0 ω := by
    apply ae_of_ae_map hX.aemeasurable (p := fun x => 0 < x)
    rw [hs.law_X0]
    exact eq_support F
  have he : (∫ ω, min T (s.X0 ω) ∂P) = ∫ x, min T x ∂eqLaw F := by
    rw [← hs.law_X0, integral_map hX.aemeasurable (by fun_prop)]
  have hi : Integrable (fun ω => min T (s.X0 ω)) P := by
    apply Integrable.of_bound (by fun_prop) T
    filter_upwards [hx] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht hw.le)]
    exact min_le_left _ _
  have hy : Integrable (fun ω => s.B ω * min T (s.X0 ω)) P := by
    apply Integrable.of_bound (by fun_prop) T
    filter_upwards [hx, hb] with ω hw h
    rcases h with h | h
    · simpa [h] using ht
    · rw [h, one_mul, Real.norm_eq_abs, abs_of_nonneg (le_min ht hw.le)]
      exact min_le_left _ _
  refine ⟨hy, ?_, (integral_mono_ae hy hi ?_).trans_eq he⟩
  · filter_upwards [hx, hb] with ω hw h
    exact mul_nonneg (by rcases h with h | h <;> simp [h]) (le_min ht hw.le)
  · filter_upwards [hx, hb] with ω hw h
    exact mul_le_of_le_one_left (le_min ht hw.le) (by rcases h with h | h <;> simp [h])

private lemma center_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hi : Integrable Y P) (hp : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    {η B : ℝ} (hη : 0 < η) (hB : 0 < B) :
    P.real {ω | η < |(Y ω - ∫ z, Y z ∂P) / B|} ≤ (2 / η) * ((∫ z, Y z ∂P) / B) := by
  let m := ∫ z, Y z ∂P
  have hm : 0 ≤ m := integral_nonneg_of_ae hp
  have hmkv := mul_meas_ge_le_integral_of_nonneg (f := fun ω => |Y ω - m|)
    (Eventually.of_forall (fun _ => abs_nonneg _)) (hi.sub (integrable_const m)).abs (η * B)
  have hu : (∫ ω, |Y ω - m| ∂P) ≤ 2 * m := by
    calc
      _ ≤ ∫ ω, Y ω + m ∂P := by
        apply integral_mono_ae (hi.sub (integrable_const m)).abs (hi.add (integrable_const m))
        filter_upwards [hp] with ω h
        change |Y ω - m| ≤ Y ω + m
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      _ = 2 * m := by rw [integral_add hi (integrable_const _ )]; simp [m, two_mul]
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos hη hB), mul_comm _ (η * B)]
  apply le_trans _ (hmkv.trans hu)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  intro ω hω
  change η < |(Y ω - m) / B| at hω
  rw [abs_div, abs_of_pos hB] at hω
  exact ((lt_div_iff₀ hB).mp hω).le

theorem solution
    {Fon Foff : Measure ℝ} [IsProbabilityMeasure Fon] [IsProbabilityMeasure Foff]
    {α αoff : ℝ} (hF : HeavyTails Fon Foff α αoff)
    {M : ℝ → ℕ} (hM : SourceCount M) (hC1 : Condition1 Fon M)
    {Ω : ℝ → Type*} [∀ T, MeasurableSpace (Ω T)] (P : ∀ T, Measure (Ω T))
    [∀ T, IsProbabilityMeasure (P T)] (src : ∀ T, ℕ → Source (Ω T))
    (hsrc : ∀ T, IsOnOffSuperposition (P T) Fon Foff (M T) (src T)) :
    NetTraffic.PoissonStable.TendstoInProbZero P (fun T ω =>
      (A1 (M T) (src T) T ω - (P T)[A1 (M T) (src T) T]) / NetTraffic.PoissonStable.b Fon ((M T : ℝ) * T)) := by
  obtain ⟨a, q, r, ha, hq, hr, hr', hs⟩ := tail_bounds hF
  obtain ⟨hb, hscale⟩ := slow_scale hM hC1 ha hq (hs a le_rfl).1 (fun x h => (hs x h).2.1)
  obtain ⟨t, ht⟩ := (hM.tendsto.eventually_gt_atTop 0).exists
  have h0 := (hsrc t).source 0 ht
  have : IsProbabilityMeasure (eqLaw Fon) := by
    rw [← h0.law_X0]
    exact Measure.isProbabilityMeasure_map (show Measurable (src t 0).X0 from
      h0.measurable (Sum.inl 1)).aemeasurable
  have hmean : 0 ≤ mean Fon := by
    apply integral_nonneg_of_ae
    change ∀ᵐ x ∂Fon, 0 ≤ x
    rw [ae_iff]
    simpa [Iio] using hF.on_nonneg
  obtain ⟨D, hD, hJ⟩ := tail_integral_bound hmean ha hq (fun x h => (hs x h).2.1)
  obtain ⟨C, hC, hcap⟩ := cap_bound ha hr' hD (hs (2 * a) (by linarith)).1
    (fun x h => (hs x h).2.2) hJ
  intro η hη
  refine (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp ?_
  have lim := hscale.const_mul (2 / η * C)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ lim
  filter_upwards [eventually_ge_atTop a, hb] with T ht hbt
  let Y := fun i ω => (src T i).B ω * min T ((src T i).X0 ω)
  have hs' (i : ℕ) (hi : i ∈ Finset.range (M T)) :=
    source_bound ((hsrc T).source i (Finset.mem_range.mp hi)) (ha.le.trans ht)
  have hi : Integrable (A1 (M T) (src T) T) (P T) :=
    integrable_finsetSum (f := Y) _ (fun i h => (hs' i h).1)
  have hp : ∀ᵐ ω ∂P T, 0 ≤ A1 (M T) (src T) T ω := by
    have hall : ∀ᵐ ω ∂P T, ∀ i ∈ Finset.range (M T), 0 ≤ Y i ω :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun h => (hs' i h).2.1))
    filter_upwards [hall] with ω hw
    exact Finset.sum_nonneg hw
  have hu : (∫ ω, A1 (M T) (src T) T ω ∂P T) ≤ (M T : ℝ) * (C * T ^ 2 * Fbar Fon T) := by
    unfold A1
    rw [integral_finsetSum (f := Y) _ (fun i h => (hs' i h).1)]
    calc
      _ ≤ ∑ _i ∈ Finset.range (M T), C * T ^ 2 * Fbar Fon T :=
        Finset.sum_le_sum (fun i h => (hs' i h).2.2.trans (hcap T ht))
      _ = _ := by simp
  refine (center_markov hi hp hη hbt).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hbt.le)
    (show 0 ≤ 2 / η by positivity)).trans_eq ?_
  ring
