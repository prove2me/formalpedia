-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.U_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:06:06.75993+00:00
-- url     : https://prove2.me/submissions/f51eb7b1-3a49-4a24-843e-c90b2fd53fae

import Theorems.hex_b1.hex_2f.Thm_PeskirShiryaev_AmericanPut_stock_cdf
import Theorems.hex_1f.hex_a6.Thm_PeskirShiryaev_AmericanPut_U_eq_kernels
open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology Set
open scoped NNReal ENNReal

namespace UAn

noncomputable def phi (z : ℝ) : ℝ := Real.exp (-z ^ 2 / 2)

lemma phi_eq : phi = fun z => Real.exp (-(1/2 : ℝ) * z ^ 2) := by
  funext z; unfold phi; congr 1; ring

lemma phi_integrable : Integrable phi := by
  rw [phi_eq]; exact integrable_exp_neg_mul_sq (by norm_num)

lemma phi_cont : Continuous phi := by unfold phi; fun_prop

lemma normalCDF_eq (a : ℝ) : normalCDF a =
    (Real.sqrt (2 * Real.pi))⁻¹ * ((∫ z in Iic 0, phi z) + ∫ z in (0:ℝ)..a, phi z) := by
  unfold normalCDF
  congr 1
  rw [← intervalIntegral.integral_Iic_sub_Iic phi_integrable.integrableOn phi_integrable.integrableOn]
  unfold phi; ring

lemma normalCDF_hasDerivAt (a : ℝ) :
    HasDerivAt normalCDF ((Real.sqrt (2 * Real.pi))⁻¹ * phi a) a := by
  have h : HasDerivAt (fun a => ∫ z in (0:ℝ)..a, phi z) (phi a) a :=
    intervalIntegral.integral_hasDerivAt_right (phi_cont.intervalIntegrable _ _)
      (phi_cont.stronglyMeasurableAtFilter _ _) phi_cont.continuousAt
  have h2 := (h.const_add (∫ z in Iic 0, phi z)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have he : normalCDF = fun a => (Real.sqrt (2 * Real.pi))⁻¹ * ((∫ z in Iic 0, phi z) + ∫ z in (0:ℝ)..a, phi z) := by
    funext a; exact normalCDF_eq a
  rw [he]; exact h2

lemma normalCDF_cont : Continuous normalCDF :=
  continuous_iff_continuousAt.2 fun a => (normalCDF_hasDerivAt a).continuousAt

lemma normalCDF_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  have h := tendsto_integral_Iic_zero (f := phi) (μ := volume) (a := id) tendsto_id
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at h2
  refine h2.congr (fun a => ?_)
  unfold normalCDF phi; rfl


noncomputable def c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma c0_pos : 0 < c0 := by unfold c0; positivity

noncomputable def arg (γ s x u y : ℝ) : ℝ := (Real.log (y / x) - γ * u) / (s * Real.sqrt u)

noncomputable def kk (γ s x u y : ℝ) : ℝ := if 0 < y then normalCDF (arg γ s x u y) else 0

noncomputable def kkd (γ s x u y : ℝ) : ℝ :=
  if 0 < y then c0 * phi (arg γ s x u y) * (-x⁻¹ / (s * Real.sqrt u)) else 0

lemma tcdf_eq {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {u x : ℝ} (y : ℝ) (hu : 0 < u) (hx : 0 < x) :
    M.transitionCDF u x y = kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y := by
  unfold Model.transitionCDF kk arg
  simp [not_le.2 hu, hx.ne', hx]

lemma arg_cont (γ s u : ℝ) {x0 y0 : ℝ} (hx : 0 < x0) (hy : 0 < y0) :
    ContinuousAt (fun p : ℝ × ℝ => arg γ s p.1 u p.2) (x0, y0) := by
  unfold arg
  exact (((continuousAt_snd.div continuousAt_fst hx.ne').log (div_pos hy hx).ne').sub
    continuousAt_const).div_const _

lemma kk_cont (γ : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) {x0 : ℝ} (hx : 0 < x0) (y0 : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => kk γ s p.1 u p.2) (x0, y0) := by
  rcases lt_trichotomy y0 0 with hy | hy | hy
  · have hev : (fun p : ℝ × ℝ => kk γ s p.1 u p.2) =ᶠ[𝓝 (x0, y0)] fun _ => 0 := by
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, y0), p.2 < 0 :=
        continuousAt_snd.eventually (gt_mem_nhds hy)
      filter_upwards [this] with p hp
      simp [kk, not_lt.2 hp.le]
    exact continuousAt_const.congr hev.symm
  · subst hy
    have hS : Tendsto (fun p : ℝ × ℝ => kk γ s p.1 u p.2) (𝓝[{p | 0 < p.2}] (x0, 0)) (𝓝 0) := by
      have h2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[{p | 0 < p.2}] (x0, 0)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp => hp⟩
        exact (continuous_snd.tendsto (x0, (0:ℝ))).mono_left nhdsWithin_le_nhds
      have hlog : Tendsto (fun p : ℝ × ℝ => Real.log p.2) (𝓝[{p | 0 < p.2}] (x0, 0)) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp h2
      have hx' : Tendsto (fun p : ℝ × ℝ => -Real.log p.1 - γ * u) (𝓝[{p | 0 < p.2}] (x0, 0))
          (𝓝 (-Real.log x0 - γ * u)) := by
        have : ContinuousAt (fun p : ℝ × ℝ => -Real.log p.1 - γ * u) (x0, 0) :=
          ((continuousAt_fst.log hx.ne').neg).sub continuousAt_const
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hsum := (hlog.atBot_add hx').atBot_div_const (mul_pos hs (Real.sqrt_pos.2 hu))
      have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[{p | 0 < p.2}] (x0, 0), 0 < p.1 := by
        apply eventually_nhdsWithin_of_eventually_nhds
        exact continuousAt_fst.eventually (lt_mem_nhds hx)
      have hN := normalCDF_atBot.comp hsum
      refine hN.congr' ?_
      filter_upwards [hev, self_mem_nhdsWithin] with p hp1 hp2
      simp only [Function.comp, kk, if_pos (show 0 < p.2 from hp2), arg]
      rw [Real.log_div hp2.ne' hp1.ne']
      congr 2; ring
    have hC : Tendsto (fun p : ℝ × ℝ => kk γ s p.1 u p.2) (𝓝[{p | 0 < p.2}ᶜ] (x0, 0)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
      simp [kk, hp]
    have := hS.sup hC
    rw [← nhdsWithin_union, Set.union_compl_self, nhdsWithin_univ] at this
    show Tendsto _ _ _
    simpa [kk] using this
  · have hev : (fun p : ℝ × ℝ => kk γ s p.1 u p.2) =ᶠ[𝓝 (x0, y0)]
        fun p => normalCDF (arg γ s p.1 u p.2) := by
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, y0), 0 < p.2 :=
        continuousAt_snd.eventually (lt_mem_nhds hy)
      filter_upwards [this] with p hp
      simp [kk, hp]
    exact (normalCDF_cont.continuousAt.comp (arg_cont γ s u hx hy)).congr hev.symm

lemma phi_le_one (z : ℝ) : phi z ≤ 1 := by
  unfold phi; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]

lemma phi_nonneg (z : ℝ) : 0 ≤ phi z := by unfold phi; positivity

lemma kk_hasDerivAt (γ s u y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => kk γ s x u y) (kkd γ s x u y) x := by
  by_cases hy : 0 < y
  · have hl : HasDerivAt (fun x => Real.log (y / x)) (-x⁻¹) x := by
      have h1 : HasDerivAt (fun x => Real.log y - Real.log x) (-x⁻¹) x := by
        simpa using (Real.hasDerivAt_log hx.ne').const_sub (Real.log y)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with z hz
      exact Real.log_div hy.ne' hz.ne'
    have ha : HasDerivAt (fun x => arg γ s x u y) (-x⁻¹ / (s * Real.sqrt u)) x := by
      unfold arg
      exact (hl.sub_const _).div_const _
    have := (normalCDF_hasDerivAt (arg γ s x u y)).comp x ha
    simp only [kk, kkd, if_pos hy, c0]
    exact this
  · simp only [kk, kkd, if_neg hy]
    exact hasDerivAt_const _ _

lemma kkd_bound (γ : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (y : ℝ) {x : ℝ} (hx : 0 < x) :
    |kkd γ s x u y| ≤ c0 * (x⁻¹ / (s * Real.sqrt u)) := by
  have hq : 0 < s * Real.sqrt u := mul_pos hs (Real.sqrt_pos.2 hu)
  unfold kkd
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_pos c0_pos, abs_of_nonneg (phi_nonneg _), neg_div, abs_neg,
      abs_of_pos (div_pos (inv_pos.2 hx) hq)]
    have := phi_le_one (arg γ s x u y)
    have h0 : 0 < x⁻¹ / (s * Real.sqrt u) := div_pos (inv_pos.2 hx) hq
    exact mul_le_mul_of_nonneg_right (by nlinarith [c0_pos] : c0 * phi _ ≤ c0) h0.le
  · simp only [abs_zero]; exact mul_nonneg c0_pos.le (div_pos (inv_pos.2 hx) hq).le


lemma kk_prob {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {u x : ℝ} (y : ℝ) (hu : 0 < u) (hx : 0 < x) :
    (M.P {ω | M.stock x u.toNNReal ω ≤ y}).toReal = kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y := by
  rw [stock_cdf M u x y hu hx.le, tcdf_eq M y hu hx]

lemma kk_nonneg_le {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {u x : ℝ} (y : ℝ) (hu : 0 < u)
    (hx : 0 < x) : 0 ≤ kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y ∧
      kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y ≤ 1 := by
  have := M.probability
  rw [← kk_prob M y hu hx]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma kk_meas' (γ s x : ℝ) {g : ℝ → ℝ} (hg : Measurable g) {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (fun u => kk γ s x (v u) (g u)) := by
  unfold kk
  refine Measurable.ite (measurableSet_lt measurable_const hg) ?_ measurable_const
  refine normalCDF_cont.measurable.comp ?_
  unfold arg
  fun_prop

lemma kkd_meas' (γ s x : ℝ) {g : ℝ → ℝ} (hg : Measurable g) {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (fun u => kkd γ s x (v u) (g u)) := by
  unfold kkd
  refine Measurable.ite (measurableSet_lt measurable_const hg) ?_ measurable_const
  have ha : Measurable (fun u => arg γ s x (v u) (g u)) := by unfold arg; fun_prop
  exact (measurable_const.mul (phi_cont.measurable.comp ha)).mul (by fun_prop)

lemma deriv_bound (γ : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (y : ℝ) {x x0 : ℝ} (hx0 : 0 < x0)
    (hx : x0 / 2 < x) : |kkd γ s x u y| ≤ c0 * ((x0 / 2)⁻¹ / s) * u ^ (-(1/2 : ℝ)) := by
  have hxp : 0 < x := lt_trans (by linarith) hx
  refine (kkd_bound γ hs hu y hxp).trans ?_
  have hsq : Real.sqrt u = u ^ (1/2 : ℝ) := Real.sqrt_eq_rpow u
  have hneg : u ^ (-(1/2 : ℝ)) = (Real.sqrt u)⁻¹ := by
    rw [Real.rpow_neg hu.le, hsq]
  rw [hneg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ c0_pos.le
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have h1 : x⁻¹ ≤ (x0 / 2)⁻¹ := inv_anti₀ (by linarith) hx.le
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hs hsu) hs]
  have e : (x0 / 2)⁻¹ * (Real.sqrt u)⁻¹ * (s * Real.sqrt u) = (x0 / 2)⁻¹ * s := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 hs.le

lemma european_deriv {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {h : ℝ} (hh : 0 < h)
    {x0 : ℝ} (hx0 : 0 < x0) :
    DifferentiableAt ℝ (fun x => ∫ z in (0:ℝ)..M.K, kk (M.r - M.sigma ^ 2 / 2) M.sigma x h (M.K - z)) x0 := by
  set γ := M.r - M.sigma ^ 2 / 2
  have hs : Set.Ioi (x0 / 2) ∈ 𝓝 x0 := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ x, Measurable (fun z : ℝ => kk γ M.sigma x h (M.K - z)) := fun x =>
    kk_meas' γ M.sigma x (g := fun z => M.K - z) (v := fun _ => h) (by fun_prop) measurable_const
  have hB : ∀ x, 0 < x → ∀ z, ‖kk γ M.sigma x h (M.K - z)‖ ≤ 1 := by
    intro x hx z
    have := kk_nonneg_le M (M.K - z) hh hx
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := M.K)
    (F := fun x z => kk γ M.sigma x h (M.K - z))
    (F' := fun x z => kkd γ M.sigma x h (M.K - z))
    (bound := fun _ => c0 * ((x0 / 2)⁻¹ / M.sigma) * h ^ (-(1/2 : ℝ))) hs
    (Filter.Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable)
    ((intervalIntegrable_const (c := (1:ℝ))).mono_fun (hmeas x0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa using hB x0 hx0 z))
    (kkd_meas' γ M.sigma x0 (g := fun z => M.K - z) (v := fun _ => h) (by fun_prop)
      measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z _ x hx => by
      simpa [Real.norm_eq_abs] using deriv_bound γ M.sigma_pos hh (M.K - z) hx0 hx)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun z _ x hx =>
      kk_hasDerivAt γ M.sigma h (M.K - z) (lt_trans (by linarith) hx))
  exact this.2.differentiableAt

lemma premium_deriv {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ) (hc : Measurable c)
    (t : ℝ) {h : ℝ} (hh : 0 < h) {x0 : ℝ} (hx0 : 0 < x0) :
    DifferentiableAt ℝ (fun x => ∫ u in (0:ℝ)..h, Real.exp (-M.r * u) *
      kk (M.r - M.sigma ^ 2 / 2) M.sigma x u (c (t + u))) x0 := by
  set γ := M.r - M.sigma ^ 2 / 2
  have hs : Set.Ioi (x0 / 2) ∈ 𝓝 x0 := Ioi_mem_nhds (by linarith)
  have hct : Measurable (fun u => c (t + u)) := hc.comp (measurable_const.add measurable_id)
  have he : Measurable (fun u : ℝ => Real.exp (-M.r * u)) := by fun_prop
  have hmeas : ∀ x, Measurable (fun u : ℝ => Real.exp (-M.r * u) * kk γ M.sigma x u (c (t + u))) :=
    fun x => he.mul (kk_meas' γ M.sigma x hct measurable_id)
  have hIoc : ∀ u ∈ Set.uIoc 0 h, 0 < u := by
    intro u hu; rw [Set.uIoc_of_le hh.le] at hu; exact hu.1
  have he1 : ∀ u, 0 < u → ‖Real.exp (-M.r * u)‖ ≤ 1 := by
    intro u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [M.r_pos])
  have this := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := h)
    (F := fun x u => Real.exp (-M.r * u) * kk γ M.sigma x u (c (t + u)))
    (F' := fun x u => Real.exp (-M.r * u) * kkd γ M.sigma x u (c (t + u)))
    (bound := fun u => c0 * ((x0 / 2)⁻¹ / M.sigma) * u ^ (-(1/2 : ℝ))) hs
    (Filter.Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable)
    ((intervalIntegrable_const (c := (1:ℝ))).mono_fun (hmeas x0).aestronglyMeasurable
      (by
        refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
        have hu0 := hIoc u hu
        have hk := kk_nonneg_le M (c (t + u)) hu0 hx0
        have hk' : ‖kk γ M.sigma x0 u (c (t + u))‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by exact hk.1)]; exact hk.2
        dsimp only
        rw [norm_mul, norm_one]
        calc _ ≤ 1 * 1 := mul_le_mul (he1 u hu0) hk' (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1))
    (he.mul (kkd_meas' γ M.sigma x0 hct measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u hu x hx => by
      have hu0 := hIoc u hu
      rw [norm_mul]
      calc _ ≤ 1 * ‖kkd γ M.sigma x u (c (t + u))‖ :=
            mul_le_mul_of_nonneg_right (he1 u hu0) (norm_nonneg _)
        _ ≤ _ := by
            rw [one_mul, Real.norm_eq_abs]
            exact deriv_bound γ M.sigma_pos hu0 _ hx0 hx)
    (((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2))).const_mul
      (c0 * ((x0 / 2)⁻¹ / M.sigma))))
    (Filter.Eventually.of_forall fun u _ x hx =>
      (kk_hasDerivAt γ M.sigma u (c (t + u)) (lt_trans (by linarith) hx)).const_mul _)
  exact this.2.differentiableAt

end UAn

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) :
    DifferentiableAt ℝ (M.U c t) x := by
  have hh : 0 < M.T - t := by linarith [ht.2]
  have hE := UAn.european_deriv M hh hx
  have hP := UAn.premium_deriv M c hc t hh hx
  have hG : DifferentiableAt ℝ (fun y => Real.exp (-M.r * (M.T - t)) *
      (∫ z in (0:ℝ)..M.K, UAn.kk (M.r - M.sigma ^ 2 / 2) M.sigma y (M.T - t) (M.K - z)) +
      M.r * M.K * (∫ u in (0:ℝ)..(M.T - t), Real.exp (-M.r * u) *
        UAn.kk (M.r - M.sigma ^ 2 / 2) M.sigma y u (c (t + u)))) x :=
    (hE.const_mul _).add (hP.const_mul _)
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [U_eq_kernels M c t y ht.2.le hy.le]
  unfold Model.european Model.premium
  congr 2
  · refine intervalIntegral.integral_congr fun z _ => ?_
    exact UAn.tcdf_eq M _ hh hy
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hh.le] at hu
    rw [UAn.tcdf_eq M _ hu.1 hy]
